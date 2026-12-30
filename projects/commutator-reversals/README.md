# Reversals of commutator counts in symmetric groups

*Extremal cycle types, Poisson limits and statistical recovery*

Feiyu Chen · Lean 4.19.0 · [Code license (MIT)](../../LICENSE)

**[Read the paper (PDF, 68 pages)](../../papers/commutator-reversals.pdf)** · [Download PDF](https://github.com/ChenFeiyu-hub/lean-formalizations/raw/refs/heads/main/papers/commutator-reversals.pdf) · [Proof guide](GUIDE.md) · [Reproduce the checks](#reproduce-the-checks)

The [page 67 index](GUIDE.md#from-page-67-to-lean) links the paper’s
14 listed declarations to the [source revision cited in the paper](https://github.com/ChenFeiyu-hub/lean-formalizations/tree/13dde7c1e8fa7fe0f41c6f8f8518642619b80c12/projects/commutator-reversals).

For a fixed permutation $\sigma$ in $S_n$ let $F_n(\sigma)$ be the
number of ordered pairs $(x,y)$ with $xyx^{-1}y^{-1}=\sigma$.
The opening example of the manuscript is

$$
 F_{211}(62,62,87)<F_{211}(56,61,94)<F_{211}(64,64,83).
$$

The differences between the target and either opponent agree through
cycle length 61. Nevertheless the two comparisons have opposite signs.
[The direct proof](Reversals/Check211.lean) starts with the permutation
count, derives an integer sum and checks three explicit integers in the
kernel.

The paper studies the frequency of such reversals when an odd degree is
sampled uniformly. This package verifies selected results. In particular
it proves a count-law criterion, the arithmetic phase distribution and
the **rounding of both limiting percentages**. It also checks the
finite testing inequalities behind the fourth-power sampling threshold.
The application of the criterion to the actual counts has two analytic
hypotheses. See the
[proof guide](GUIDE.md) for their statements and the limits of coverage.

## Reproduce the checks

Use this directory as the root of the Lake workspace. Install
[Elan](https://github.com/leanprover/elan) or the exact Lean release in
[lean-toolchain](lean-toolchain). The [manifest](lake-manifest.json) pins
mathlib to revision `c44e0c8ee63ca166450922a373c7409c5d26b00b` and
records all transitive dependencies. The first build needs access to
the dependency repositories. The mathlib cache avoids compiling those
dependencies from source.

```sh
lake exe cache get
lake build
lake env lean -DwarningAsError=true Audit.lean
```

The final line of a successful proof audit begins with `AUDIT OK`.
The largest reductions are the three witnesses at 211. To inspect the
general results first, run `lake build Reversals.Core` and open
[Core.lean](Reversals/Core.lean). Build `Reversals.Numbers` to include
the numerical enclosures. A complete build also creates the `recheck`
executable. The [workflow](../../.github/workflows/commutator-reversals.yml)
shows how to reduce the cache download and stagger memory-intensive jobs.

### Two runtime checks of the input tables

```sh
lake exe recheck
python3 check_values.py
lake exe recheck --all
python3 check_values.py --all --jobs 4
```

The first two commands check degrees 25, 41 and 59. The last two also
check degrees 211 and 639. To run one degree use, for example,
`lake exe recheck 211`. The independent Python program uses only the
standard library (Python 3.10 or later). Both programs read the same 130
integers in [Values.lean](Reversals/Values.lean). The degree-141 example
is a separate kernel calculation.

The Lean theorem [Runtime.correct](Reversals/Verify.lean) identifies the
Boolean test with the mathematical table condition for arbitrary inputs.
Executing the test provides computational evidence for the large tables.
Only results with a proof term checked by the kernel are counted as
formal proofs. The library is independent of the output of both programs.

### Reproduce Table 1 and its 6,545 adjacent comparisons

```sh
python3 census.py --jobs 4
python3 census.py --jobs 4 --compare-lean
```

The first command computes 3,605 integer scores for all sorted triples
of degree 211 with minimum length at least two. It checks both full
threshold scans and the adjacent comparisons in Section 2. The second
command also compares every row to `lake exe recheck --census`, using
the binary from `lake build`. Before the binary prints its results it
checks the six cells and the list of sign changes. Allow extra time
for this full calculation.
[The guide](GUIDE.md#the-census-at-211) gives the expected counts.

## Where to start reading

| Question | Entry point |
| --- | --- |
| When do reversal labels count the targets in the full scan? | [Correspondence](Reversals/Correspondence.lean), [OrdinaryLaw](Reversals/OrdinaryLaw.lean) |
| What is observed for one permutation? | [Model](Reversals/Model.lean) |
| Which trace first distinguishes two types? | [Trace](Reversals/Trace.lean) |
| What are the least length and dimension budgets? | [Cutoff](Reversals/Cutoff.lean), [Budget](Reversals/Budget.lean), [Demand](Reversals/Demand.lean) |
| What if queries are adaptive or a noisy report is available? | [Queries](Reversals/Queries.lean), [Ordered](Reversals/Ordered.lean), [Report](Reversals/Report.lean) |
| What do the census tests verify? | [Groups](Reversals/Groups.lean), [Adjacent](Reversals/Adjacent.lean) |
| How do we evaluate the signed factorial sum? | [LabelFormula](Reversals/LabelFormula.lean), [Evaluate](Reversals/Evaluate.lean) |
| Which finite examples are checked in the kernel? | [Extremizers](Reversals/Extremizers.lean), [Check141](Reversals/Check141.lean), [Check211](Reversals/Check211.lean), [Bridge](Reversals/Bridge.lean) |
| Why is there a factor-four phase? | [PhaseLaw](Reversals/PhaseLaw.lean), [Arithmetic](Reversals/Arithmetic.lean) |
| Which analytic estimates imply the count law? | [Halves](Reversals/Halves.lean), [Exceptional](Reversals/Exceptional.lean), [Subsequences](Reversals/Subsequences.lean) |
| How does the joint count law follow from local estimates? | [Cells](Reversals/Cells.lean), [Dual](Reversals/Dual.lean), [JointCount](Reversals/JointCount.lean) |
| How are 7.10% and 9.57% rounded? | [Numbers](Reversals/Numbers.lean) |
| How do the sample bounds depend on the decoding tolerance and the two laws? | [Window](Reversals/Window.lean), [Testing](Reversals/Testing.lean), [Affinity](Reversals/Affinity.lean) |
| What does the pair of frequencies modulo four identify? | [ModFour](Reversals/ModFour.lean), [Separation](Reversals/Separation.lean) |

For the complete public imports see [Reversals.lean](Reversals.lean).
[Audit.lean](Audit.lean) prints dependencies of selected statements and
checks every project module, including the command-line entry point.
For reproducibility, cite the commit ID together with this project path.
