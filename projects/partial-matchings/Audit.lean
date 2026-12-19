import PartialMatchings
import Lean

/-! Public proof entries. The audit itself runs on every local library module,
including private and compiler-generated declarations. -/

#print axioms Bicolor.Raw.Eight.four_raw_minima
#print axioms Bicolor.Raw.F.exact
#print axioms Bicolor.Raw.raw_exact
#print axioms Bicolor.Raw.Analysis.fixed_pair
#print axioms Bicolor.Many.odd_cut
#print axioms Bicolor.Many.two_color
#print axioms Bicolor.PaperI.catalogue_physical
#print axioms Bicolor.Phase.conditional
#print axioms Bicolor.Phase.Data.four
#print axioms Bicolor.Phase.Data.physical
#print axioms Bicolor.Phase.Directed.open_count
#print axioms Bicolor.Phase.Directed.circuit_tables
#print axioms Bicolor.Phase.Selection.labelled_shorts
#print axioms Bicolor.Phase.Original.raw_count
#print axioms Bicolor.Phase.Original.total_count
#print axioms Bicolor.Phase.Original.support_count
#print axioms Bicolor.Phase.Original.rank_optimal
#print axioms Bicolor.Phase.Original.forbid_one
#print axioms Bicolor.Phase.Nested.support_count
#print axioms Bicolor.Phase.Nested.interval
#print axioms Bicolor.Phase.Nested.no_holes
#print axioms Bicolor.Phase.Nested.twin_retained
#print axioms PriceCheck.observations
#print axioms ConflictCheck.residual
#print axioms FrontierCheck.changeBudget
#print axioms TernaryCheck.exclude_five
#print axioms TernaryCheck.surcharge
#print axioms Stability.fiveTests
#print axioms Stability.commonInterval
#print axioms TwoInputs.twoInsufficient
#print axioms ProbeTable.observations
#print axioms ProbeTable.comparison

open Lean in
set_option maxHeartbeats 80000000 in
run_elab
  let env ← getEnv
  let mut expected : NameSet := {}
  for dir in [".", "Bicolor", "Phase"] do
    let root : System.FilePath := dir
    for file in ← root.readDir do
      if file.path.extension == some "lean" && !(dir == "." && file.fileName == "Audit.lean") then
        let some stem := file.path.fileStem | throwError "Invalid file name"
        let mod := if dir == "." then Name.mkSimple stem else Name.str (Name.mkSimple dir) stem
        expected := expected.insert mod
  let mut state : Lean.CollectAxioms.State := {}
  let mut modules := 0
  let mut thms := 0
  let mut logical := 0
  let mut runtime := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if !expected.contains mod then continue
    expected := expected.erase mod
    modules := modules + 1
    for ci in data.constants do
      let key := ci.name
      if ci.isUnsafe then
        if ci.isTheorem then throwError "Unexpected runtime theorem {key}"
        runtime := runtime + 1
        continue
      if let .axiomInfo _ := ci then throwError "Unexpected postulate {key}"
      if ci.isTheorem then thms := thms + 1
      logical := logical + 1
      state := (((Lean.CollectAxioms.collect key).run env).run state).2
  for missing in expected do
    throwError "Module missing from the public import tree: {missing}"
  if modules < 175 || thms < 1000 then throwError "Incomplete audit"
  for k in state.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains k do
      throwError "Unapproved dependency {k}"
  logInfo m!"AUDIT OK | modules {modules} | logical declarations {logical} | theorem declarations (including generated) {thms} | excluded runtime entries {runtime} | {state.axioms}"
