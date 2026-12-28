import Reversals
import Recheck
import Lean

/-! Run from the package directory after building Reversals.

The printed theorem dependencies provide reading points. The check
below them visits every imported declaration in every project module.
-/

#print axioms Reversals.frobenius
#print axioms Reversals.hook_expansion
#print axioms Reversals.observation_even
#print axioms Reversals.observation_odd
#print axioms Reversals.rival
#print axioms Reversals.Scan.score_realized
#print axioms Reversals.Scan.first_difference
#print axioms Reversals.Trace.least
#print axioms Reversals.Trace.minimizers
#print axioms Reversals.Cutoff.hit_needs
#print axioms Reversals.Cutoff.bound
#print axioms Reversals.Cutoff.least
#print axioms Reversals.Cutoff.separated
#print axioms Reversals.Cutoff.least_dim
#print axioms Reversals.Cutoff.failure
#print axioms Reversals.Queries.zero_path
#print axioms Reversals.Queries.default_rule
#print axioms Reversals.Queries.optimal
#print axioms Reversals.Queries.arbitrary
#print axioms Reversals.Queries.ordered
#print axioms Reversals.Beads.triple
#print axioms Reversals.Fast.evaluate
#print axioms Reversals.Fast.sparse_certificate
#print axioms Reversals.Runtime.memo_eq
#print axioms Reversals.Runtime.compute_eq
#print axioms Reversals.Runtime.score
#print axioms Reversals.Runtime.correct
#print axioms Reversals.Runtime.ordinary
#print axioms Reversals.Runtime.returns
#print axioms Reversals.Runtime.population_exact
#print axioms Reversals.Runtime.once
#print axioms Reversals.Runtime.output
#print axioms Reversals.Runtime.size211
#print axioms Reversals.Runtime.read_table
#print axioms Reversals.Runtime.group_exact
#print axioms Reversals.Runtime.cell_correct
#print axioms Reversals.Runtime.six_cells
#print axioms Reversals.Runtime.tests_exact
#print axioms Reversals.Runtime.tests_once
#print axioms Reversals.Runtime.testSize
#print axioms Reversals.Runtime.changed_exact
#print axioms Reversals.Runtime.cutoff211
#print axioms Reversals.Scan.two_cycles_impossible
#print axioms Reversals.Scan.ordinary_iff_hit
#print axioms Reversals.Scan.upper_offset
#print axioms Reversals.Scan.lower_rule
#print axioms Reversals.Scan.upper_rule
#print axioms Reversals.Experiment.exact_indices
#print axioms Reversals.Experiment.common_prefix
#print axioms Reversals.Crossings.counts
#print axioms Reversals.Crossings.uniform
#print axioms Reversals.Crossings.limit
#print axioms Reversals.Crossings.interval
#print axioms Reversals.Intensity.coefficient
#print axioms Reversals.Intensity.critical_identity
#print axioms Reversals.Intensity.cutoff
#print axioms Reversals.Poisson.joint
#print axioms Reversals.Inversion.invert
#print axioms Reversals.Trials.rare_trials
#print axioms Reversals.Transfer.grid_limit
#print axioms Reversals.Signed.stability
#print axioms Reversals.Signed.fraction_error
#print axioms Reversals.Signed.unique
#print axioms Reversals.Signed.split_length
#print axioms Reversals.Signed.equal_split
#print axioms Reversals.Spacing.loss
#print axioms Reversals.Spacing.half_limit
#print axioms Reversals.Boundary.unique_step
#print axioms Reversals.Boundary.returns_three
#print axioms Reversals.Boundary.returns_five
#print axioms Reversals.Boundary.cluster_tail
#print axioms Reversals.Phase.law
#print axioms Reversals.Phase.normalization
#print axioms Reversals.Phase.extremes
#print axioms Reversals.Experiment.count_law
#print axioms Reversals.Experiment.oscillation
#print axioms Reversals.Grid.uniform
#print axioms Reversals.Grid.band_limit
#print axioms Reversals.Grid.no_endpoint
#print axioms Reversals.Grid.ideal_size
#print axioms Reversals.Grid.arithmetic
#print axioms Reversals.Grid.arithmetic_interval
#print axioms Reversals.Grid.vanishing
#print axioms Reversals.Grid.derive
#print axioms Reversals.Grid.limit
#print axioms Reversals.Grid.incidence_interval
#print axioms Reversals.Grid.no_limit
#print axioms Reversals.Grid.bound
#print axioms Reversals.Grid.estimates
#print axioms Reversals.Grid.law
#print axioms Reversals.Grid.ordinary_law
#print axioms Reversals.Grid.event
#print axioms Reversals.Cells.joint
#print axioms Reversals.Experiment.upper_exact
#print axioms Reversals.Grid.three_counts
#print axioms Reversals.Grid.two_counts
#print axioms Reversals.Grid.pair_tv
#print axioms Reversals.Intensity.density_convex
#print axioms Reversals.Intensity.cell
#print axioms Reversals.Numerics.log_bound
#print axioms Reversals.Numerics.estimate
#print axioms Reversals.Numerics.integral_bounds
#print axioms Reversals.Numerics.bulk_bounds
#print axioms Reversals.Numerics.percentages
#print axioms Reversals.Numerics.limits
#print axioms Reversals.ModFour.unitroot
#print axioms Reversals.ModFour.possible
#print axioms Reversals.ModFour.distance
#print axioms Reversals.ModFour.worst
#print axioms Reversals.Sampling.fluct_sq
#print axioms Reversals.Sampling.risk
#print axioms Reversals.Sampling.power
#print axioms Reversals.Sampling.pair
#print axioms Reversals.Sampling.power_floor
#print axioms Reversals.Sampling.fourth_floor
#print axioms Reversals.Sampling.fourth_lower
#print axioms Reversals.Sampling.fourth_upper
#print axioms Reversals.Sampling.consistency
#print axioms Reversals.Sampling.loss_change
#print axioms Reversals.Sampling.distance_iid
#print axioms Reversals.Sampling.hellinger_bound
#print axioms Reversals.Sampling.lower_with_error
#print axioms Reversals.Sampling.mean_eq
#print axioms Reversals.Sampling.window_bound
#print axioms Reversals.Examples.actual25
#print axioms Reversals.Examples.minimum25
#print axioms Reversals.Examples.actual41
#print axioms Reversals.Examples.minimum41
#print axioms Reversals.Examples.actual59
#print axioms Reversals.Examples.maximum59
#print axioms Reversals.Examples.mark59
#print axioms Reversals.Examples.hit141
#print axioms Reversals.Examples.mark141
#print axioms Reversals.Examples.hit211
#print axioms Reversals.Examples.mark211
#print axioms Reversals.Examples.precision211
#print axioms Reversals.Examples.least211
#print axioms Reversals.Examples.length211
#print axioms Reversals.Examples.cost211
#print axioms Reversals.Examples.at_least211
#print axioms Reversals.Examples.budgets211
#print axioms Reversals.Examples.short_checks
#print axioms Reversals.Examples.focus_correct
#print axioms Reversals.Examples.complete211
#print axioms Reversals.Examples.ordinary211
#print axioms Reversals.Examples.extremizers211
#print axioms Reversals.Examples.transfer639

open Lean in
set_option maxHeartbeats 80000000 in
run_elab
  let env ← getEnv
  let mut expected : NameSet := {}
  for dir in [".", "Reversals", "Reversals/Base"] do
    let root : System.FilePath := dir
    for file in ← root.readDir do
      if file.path.extension == some "lean" && !(dir == "." && file.fileName == "Audit.lean") then
        let some stem := file.path.fileStem | throwError "Invalid file name"
        let mod := if dir == "." then Name.mkSimple stem else Name.str (dir.replace "/" ".").toName stem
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
  if modules < 100 || thms < 1000 then throwError "Incomplete audit"
  for k in state.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains k do
      throwError "Unapproved dependency {k}"
  logInfo m!"AUDIT OK | modules {modules} | logical declarations {logical} | theorem declarations (including generated) {thms} | excluded runtime entries {runtime} | {state.axioms}"
