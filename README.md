# The Füredi–Kahn–Seymour conjecture on weighted hypergraph matchings

**Lide Su · Xinjiang University**  
Research preprint, version 1. The proposed proof has not been peer reviewed.

For a finite hypergraph with nonempty edges, the manuscript asks how to round a fractional matching to a random matching while preserving prescribed inclusion probabilities. For each edge of size $k$, the target probability is $x_e/(k-1+1/k)$. The formal statements allow differently labelled edges to have identical vertex sets.

## Start here

| Goal | File |
| --- | --- |
| Read the manuscript source | [FKS-Preprint-v1.tex](supplement/FKS-Preprint-v1.tex) |
| Inspect the five formal statements | [FKS.lean](supplement/Lean4/FKS.lean) |
| Map paper sections to Lean declarations | [Supplement guide](supplement/README.md) |
| Inspect the audit and replay procedures | [Audit.lean](supplement/Lean4/Audit.lean) and [ReplayFKS.lean](supplement/Lean4/ReplayFKS.lean) |
| Check the arithmetic and examples | [Python programs](supplement/Arithmetic) |
| Read the original verification guide in Chinese | [Lean 4 guide](supplement/Lean4/README.md) |

## Reproduce the arithmetic

With Python 3.9 or later, run the following command from the repository root. It uses only the standard library.

```sh
python -I -B verify.py
```

The script checks the SHA-256 manifests, runs the three Python programs with assertions enabled, and compares their output line by line with [Rerun.txt](supplement/Arithmetic/Rerun.txt). The expected output includes 75 polynomial inequalities, 9,308 positive coefficients and the Fano plane examples. A mismatch returns a nonzero exit status.

## Rebuild the formalization

Install Git, elan and PowerShell 7. Use the pinned versions of Lean and mathlib (4.19.0). Fetching dependencies for a fresh checkout requires network access. From the repository root, run these commands in PowerShell.

```powershell
Set-Location supplement/Lean4
lake update
lake exe cache get
lake env pwsh -NoProfile -File ./Verify.ps1 -Rebuild -Replay
```

[Verify.ps1](supplement/Lean4/Verify.ps1) builds the local modules, checks axiom reports for 18 declarations and invokes kernel replay. The [archived replay log](supplement/Lean4/KernelReplay.log) records 40 modules and 362 declarations, including 301 theorem declarations. These counts include auxiliary declarations.

## Automated checks and citation

The [verification workflow](.github/workflows/verify.yml) runs the arithmetic checks when the relevant files change. To request a clean Lean rebuild on GitHub, choose **Actions → Verify FKS → Run workflow**, enable **full_lean**, and run it on the intended revision. The Lean job checks the audit count and replay summary. A successful arithmetic job alone gives no result for the Lean proofs.

Use [CITATION.cff](CITATION.cff) to cite the software. The preprint and verification software have distinct citations. No journal acceptance or registered preprint DOI is claimed here.

## Scope and provenance

- `FKS.fks` and `FKS.radial_fks` state the edge marginals. `FKS.weighted_fks` and `FKS.maximum_fks` give the weighted consequences. `FKS.additive_gap` compares fractional and integral optima using the same weights.
- The five declarations do not cover every assertion in the manuscript. The Fano plane equality example and the application to simplicial complexes are discussed separately. Formal checking cannot establish historical priority or replace peer review.
- `FKS-Preprint-v1-revised.pdf` is distributed separately. Its SHA-256 is `c38f779dd31f09cfa44d951164bcd801f8dce1e87caf5c50221315145aa8d05b`.
- The [supplement](supplement) directory matches all 58 files in `FKS-Supplement-v1-revised.zip`. The archive SHA-256 is `10c6e7fd74aafe7ed25570bd9276d40cdaaa73dffdcb24f41257955b16d37007`.
- OpenAI Codex assisted with developing and checking parts of the mathematical argument, the Lean 4 formalization, verification scripts, and manuscript preparation.
