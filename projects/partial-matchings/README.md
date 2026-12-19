# Completing Two Partial Matchings across a Cut

**Feiyu Chen · Lean 4.19.0 · [MIT](../../LICENSE)**

Two partial matchings have labelled endpoints on both sides of a cut. We know which
endpoints require partners across it and may know some of those partners. At prices
2 for a cut or join, 3 for a single swap and 5 for a double swap, which pairs of
completions minimize the edit cost? How many such pairs are there?

The formalization covers the core two-colour problem at these prices, with one
compatibility class per colour. Selected results on multiple classes, other prices
and inverse optimization have narrower hypotheses, detailed below.

## Build and audit

Run these commands **inside this directory** with [Elan](https://github.com/leanprover/elan)
or the exact version in [lean-toolchain](lean-toolchain). Everything needed after
installing Lean comes with the toolchain. The [Lake manifest](lake-manifest.json)
has no external packages.

```sh
lean --version
lake build
lake env lean -DwarningAsError=true Audit.lean
```

The build treats warnings as errors. [Audit.lean](Audit.lean) checks that the
[public import](PartialMatchings.lean) reaches all Lean source modules at the
project root and in `Bicolor/` and `Phase/`, excluding the audit driver itself.
It inspects module declarations, including private and generated ones, and checks
the axiom dependencies of the logical declarations against the allowlist
`propext`, `Classical.choice`, `Quot.sound`. Compiler runtime entries are counted
separately. A successful run ends with **AUDIT OK**. Generated declarations are
included in the printed totals, so these totals do not count paper theorems.

## A first calculation

The opening example has two red choices and two blue choices. In
[Bicolor/Eight.lean](Bicolor/Eight.lean), the two Boolean arguments select
the corresponding bijections. The two diagonal pairs cost 10 and the others
cost 13. The result quantifies over the edit relation on the completed graph.

```lean
import PartialMatchings

#check Bicolor.Raw.Eight.four_raw_minima
#check Bicolor.Phase.conditional
#check Bicolor.Phase.Original.raw_count
#check Bicolor.Phase.Nested.no_holes
#print axioms TwoInputs.twoInsufficient
```

Try the snippet in a Lean editor. For command-line use, save it outside the
project source directories and run `lake env lean /path/to/Example.lean`.

## Proof guide

The section references follow the manuscript *Completing Two Partial Matchings
across a Cut*. The names in the last column are Lean declarations. Follow the
source links to read the precise quantifiers.

| Section | Mathematical object | Entry points |
| --- | --- | --- |
| 1–2 | Two fixed matchings and the graph edit relation at 2:3:5 | [`Bicolor.Raw.F.exact`](Bicolor/Correspondence.lean), [`Bicolor.Raw.Analysis.fixed_pair`](Bicolor/Witness.lean) |
| 2 | Event lower bound and longest-first inequality for a marked trace | [`FrontierCheck.eventBound`, `FrontierCheck.changeBudget`](FrontierCheck.lean) |
| 3 | Minimum number of like-signed paths on a legal fragment network and its two-colour specialization | [`Bicolor.Many.odd_cut`](Bicolor/Route.lean), [`Bicolor.Many.two_color`](Bicolor/Two.lean) |
| 4 | Minimum at the original endpoints, duplicate-free list of realizable layers | [`Bicolor.Raw.raw_exact`](Bicolor/Target.lean), [`Bicolor.PaperI.catalogue_physical`](LayerTest.lean) |
| 4, 6 | Conditional minimum, all minimizers and physical realizability after legal prescriptions | [`Bicolor.Phase.conditional`, `Data.pair`, `Data.physical`](Phase/Conditional.lean), [`Data.four`](Phase/Translation.lean) |
| 5 | Directed tables, short cycles, labelled layer sizes and total | [`Directed.open_count`](Phase/Open.lean), [`Directed.circuit_tables`](Phase/Escape.lean), [`Selection.labelled_shorts`](Phase/Menu.lean), [`Original.raw_count`](Phase/EndpointCount.lean), [`Original.total_count`](Phase/TotalCount.lean) |
| 5–6 | Ranking, support counts and exclusion of one bond | [`Original.rank_optimal`](Phase/EnumerateOptima.lean), [`Original.support_count`](Phase/SupportCount.lean), [`Original.forbid_one`](Phase/AvoidOne.lean) |
| 6 | Extending an arbitrary legal prescription by further bonds | [`Nested.support_count`, `Nested.interval`, `Nested.no_holes`, `Nested.twin_retained`](Phase/Nested.lean) |
| 6, Appendix G | Integer inequalities for bridge capacities and budget comparisons | [`ConflictCheck.bridgeCap`, `ConflictCheck.residual`](ConflictCheck.lean) |
| 7 | Integer-scaled interpolation, five equality tests, and the general threshold conditional on the reduction inequality | [`Stability.reduction`, `Stability.commonInterval`, `Stability.fiveTests`](Stability.lean) |
| 7, Appendix H | Cycle-length bounds and the 5/11 crossover in the 22-endpoint example | [`TernaryCheck.exclude_five`, `TernaryCheck.five_cycles`, `TernaryCheck.surcharge`](TernaryCheck.lean) |
| 1, 7–8 | Six-cycle tie in the additive model, half-planes and integer price constraints | [`PriceCheck.primitive`, `PriceCheck.halfplanes`, `PriceCheck.observations`](PriceCheck.lean) |
| 8 | The three finite partner tests and the perturbation preserving two full optimum sets | [`ProbeTable.observations`, `ProbeTable.comparison`](ProbeTable.lean), [`TwoInputs.twoInsufficient`](TwoInputs.lean) |

Unqualified names in the rows for `Phase/` are relative to `Bicolor.Phase`.
A counted completion is a labelled pair of bijections. The computation counts
each such pair once, independently of how many edit scripts or traversal
directions realize it.

## What is proved at each interface?

* **Endpoint proofs.** [`conditional`](Phase/Conditional.lean) takes a legal
  list of prescribed links. [`raw_count`](Phase/EndpointCount.lean) constructs
  duplicate-free enumerations on the original labels and on residual records
  with matching sizes. [`Nested.Extends`](Phase/Nested.lean) allows both
  prescriptions to be nonempty and compares the original edge lists up to
  permutation. The supported regular layers form an interval.
* **Network proof.** [`odd_cut`](Bicolor/Route.lean) produces a routing and
  a cut attaining the two minima. The general graph reduction, simultaneous
  cycle minimization with many classes and selection of protected cycles
  require additional mathematical arguments.
* **Price proofs.** [`FrontierCheck`](FrontierCheck.lean) assumes the trace,
  surviving marks and the indicated inequalities. [`Stability`](Stability.lean)
  starts from integer differences and an exchange bound. [`TernaryCheck`](TernaryCheck.lean)
  takes the fragment inventory for the unpinned case and four cycle profiles
  for the pinned case. The reductions to these data are paper proofs.
* **Inverse problem.** [`ProbeTable`](ProbeTable.lean) enumerates the 4, 4
  and 12 pairs of bijections from the socket lists of Table 1. Applying the
  fixed-pair formula at 2:3:5 gives 1 of 2, 1 of 2 and 2 of 6 winners
  supporting the respective queried bonds. At 3:4:6 the first two full winner
  sets are unchanged. The third bond occurs in neither of the two winners.
  [`TwoInputs`](TwoInputs.lean) proves the perturbation argument for **any two**
  finite rows with the stated regular or exceptional layer differences. Its
  hypotheses are the layer shape and the local score model. Deriving those
  hypotheses for every graph and proving the global real-price identification
  theorem, including the 28-endpoint lower bound, remain separate arguments.

Other results proved in the manuscript include the general four-price edit
formula, the running-time bounds for the fast algorithms, strict log-concavity,
and the full minimum-conflict algorithm. This package does not certify those
results in their entirety.
