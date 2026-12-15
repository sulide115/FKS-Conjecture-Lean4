# PowerShell 7; always run from this script's own folder.
[CmdletBinding()]
param([switch]$Rebuild,[switch]$Replay)
$ErrorActionPreference = 'Stop'
$savePath = $env:LEAN_PATH
$saveSrc = $env:LEAN_SRC_PATH
Push-Location -LiteralPath $PSScriptRoot
try {
  $localLean = Join-Path $PSScriptRoot '.runtime/lean/bin/lean.exe'
  if (Test-Path -LiteralPath $localLean) {
    $Rt = Join-Path $PWD '.runtime'
    $ln = Join-Path $Rt 'lean/bin/lean.exe'
    $mt = Join-Path $Rt 'mathlib'
    $deps = @($mt) + @(Get-ChildItem -Directory (Join-Path $mt '.lake/packages') | ForEach-Object {$_.FullName})
    $env:LEAN_PATH = (@($PWD.Path) + @($deps | ForEach-Object {Join-Path $_ '.lake/build/lib/lean'})) -join ';'
    $env:LEAN_SRC_PATH = (@($PWD.Path) + $deps) -join ';'
  } else {
    $ln = (Get-Command lean -CommandType Application -ErrorAction Stop).Source
    if (-not $env:LEAN_PATH) { throw 'Run lake update, lake exe cache get, then lake env pwsh -File Verify.ps1 -Rebuild -Replay.' }
    $env:LEAN_PATH = $PSScriptRoot + [IO.Path]::PathSeparator + $env:LEAN_PATH
  }
  $v = & $ln --version
  if ($LASTEXITCODE -ne 0 -or $v -notmatch 'version 4\.19\.0[,)]') {throw "Expected Lean 4.19.0. Got $v"}
  Write-Output $v
  $modules = 'Scalar Moment Minimum Family Star Eight Clique LemmaOne Curve GapDef Bridge Reduction Layer Exchange Gain Threshold Aggregate Project Simple General Statement Optima Additive Dual Radial Insert Reinsert Paper Cert0 Cert1 Cert2 Cert3 Cert4 Piece0 Piece1 Piece2 Piece3 Piece4 LemmaTwo FKS SectionTen'.Split(' ')
  foreach ($m in $modules) {
    $src = Get-Item -LiteralPath "$m.lean"
    $out = "$m.olean"
    $build = $Rebuild -or !(Test-Path -LiteralPath $out)
    if (!$build) {
      $modified = (Get-Item -LiteralPath $out).LastWriteTimeUtc
      $build = $src.LastWriteTimeUtc -gt $modified
      foreach ($line in (Get-Content -LiteralPath $src.FullName -Encoding utf8)) {
        if ($line -match '^import ([A-Za-z0-9]+)$' -and $modules -contains $Matches[1]) {
          $dep = Get-Item -LiteralPath ($Matches[1]+'.olean')
          if ($dep.LastWriteTimeUtc -gt $modified) { $build = $true }
        }
      }
    }
    if ($build) {
      Write-Output "Building $m"
      & $ln -j 2 -s 65536 -o $out $src.Name
      if ($LASTEXITCODE -ne 0) { throw "Build failed at $m" }
    }
  }
  $results = @(& $ln -j 1 -s 65536 Audit.lean)
  $rc = $LASTEXITCODE
  $results
  if ($rc -ne 0) {throw 'Lean did not accept Audit.lean.'}
  $targets = 'lemma_one checks lemma_two G_attains eleven eight threshold supporting equation_six via_support reinsert radial_of_checks realizes_of_checks fks radial_fks weighted_fks maximum_fks additive_gap'.Split(' ')
  $targets = @($targets | ForEach-Object { "FKS.$_" }) + 'SectionTen.minimal_triples SectionTen.fano_copies SectionTen.sharp_real SectionTen.three_copies SectionTen.floor_gap SectionTen.level_exact SectionTen.partition_exact SectionTen.from_opt SectionTen.complex_bound SectionTen.sharp_complex SectionTen.orders'.Split(' ')
  foreach ($m in $targets) {
    $required = "'$m' depends on axioms: [propext, Classical.choice, Quot.sound]"
    if ($results -cnotcontains $required) {throw "Unexpected or absent axiom report for $m"}
  }
  Write-Output ("Audit passed for " + $targets.Count + " declarations.")
  if ($Replay) {
    & $ln -j 1 -s 65536 --run ReplayFKS.lean
    if ($LASTEXITCODE -ne 0) {throw 'Kernel replay failed.'}
  }
} finally {
  $env:LEAN_PATH = $savePath
  $env:LEAN_SRC_PATH = $saveSrc
  Pop-Location
}
