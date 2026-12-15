import Lean
import Lean.Replay
import Lean.Util.FoldConsts

open Lean

/-- Require identity of proof terms as well as theorem statements. -/
def sameTheorem (a b : ConstantInfo) : Bool :=
  match a,b with
  | .thmInfo s, .thmInfo t =>
    s.name == t.name && s.type == t.type && s.levelParams == t.levelParams &&
    s.all == t.all && s.value == t.value
  | _,_ => false

/-- Re-check local modules in an environment with only Scalar's external imports. -/
def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let modules := if args.isEmpty then "Scalar Moment Minimum Family Star Eight Clique LemmaOne Curve GapDef Bridge Reduction Layer Exchange Gain Threshold Aggregate Project Simple General Statement Optima Additive Dual Radial Insert Reinsert Paper Cert0 Cert1 Cert2 Cert3 Cert4 Piece0 Piece1 Piece2 Piece3 Piece4 LemmaTwo FKS SectionTen".splitOn " " else args
  let imports : Array Import := #[
    { module := `Mathlib.Analysis.Convex.Topology },
    { module := `Mathlib.Data.Real.Sqrt },
    { module := `Mathlib.Tactic.Linarith },
    { module := `Mathlib.Tactic.FieldSimp },
    { module := `Mathlib.Tactic.Ring },
    { module := `Mathlib.Tactic.NormNum },
    { module := `Mathlib.Tactic.GCongr },
    { module := `Mathlib.Tactic.Positivity },
    { module := `Mathlib.Tactic.FunProp },
    { module := `Mathlib.Tactic.LinearCombination },
    { module := `Mathlib.Tactic.IntervalCases },
    { module := `Mathlib.Algebra.Order.BigOperators.Ring.Finset }]
  let mut env ← importModules imports {} 0
  let mut n := 0
  let mut thms := 0
  let mut generated := 0
  let mut excluded := 0
  for mod in modules do
    let (d, _) ← readModuleData (← findOLean mod.toName)
    let mut locals : Std.HashMap Name ConstantInfo := {}
    for c in d.constants do
      if (c.isUnsafe || c.isPartial) && !c.isTheorem && !c.isAxiom then
        generated := generated + 1
        continue
      if c.isAxiom then
        unless (c.name.toString.splitOn "._spec_").length > 1 do
          throw <| IO.userError s!"Unexpected local axiom: {c.name}"
        IO.println s!"Not imported (compiler declaration): {c.name}"
        excluded := excluded + 1
        continue
      if c.getUsedConstantsAsSet.contains `sorryAx then
        throw <| IO.userError s!"placeholder dependency: {c.name}"
      if let some prev := env.find? c.name then
        unless sameTheorem prev c do
          throw <| IO.userError s!"conflicting declaration: {c.name}"
        IO.println s!"Already replayed (identical theorem): {c.name}"
        continue
      if c.isTheorem then thms := thms + 1
      locals := locals.insert c.name c
    env ← env.replay locals
    for (_,c) in locals.toList do
      unless env.contains c.name do throw <| IO.userError s!"missing after replay: {c.name}"
    n := n + locals.size
    IO.println s!"Kernel replay OK   {mod}   {locals.size} declarations"
    (← IO.getStdout).flush
  if args.isEmpty then
    for name in [`FKS.fks,`FKS.weighted_fks,`FKS.maximum_fks,`FKS.additive_gap,`FKS.radial_fks,
        `SectionTen.minimal_triples,
        `SectionTen.fano_copies,
        `SectionTen.sharp_real,
        `SectionTen.three_copies,
        `SectionTen.floor_gap,
        `SectionTen.level_exact,
        `SectionTen.partition_exact,
        `SectionTen.from_opt,
        `SectionTen.complex_bound,
        `SectionTen.sharp_complex,
        `SectionTen.orders] do
      unless env.contains name do throw <| IO.userError s!"missing theorem: {name}"
  IO.println s!"Excluded {excluded} axiom declarations. No local axiom was added to the replay environment."
  IO.println s!"Excluded {generated} unsafe or partial compiler auxiliaries (no theorem declarations excluded)."
  IO.println s!"Kernel replay complete: {modules.length} modules, {n} declarations including {thms} theorem declarations."
