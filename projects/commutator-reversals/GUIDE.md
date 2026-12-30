# Proof guide

**[Full paper (PDF, 68 pages)](../../papers/commutator-reversals.pdf)** · [Project overview](README.md) · [Reproduce the checks](README.md#reproduce-the-checks)

This guide uses the numbering in *Reversals of commutator counts in
symmetric groups*. Names below are relative to the namespace
`Reversals`, unless stated otherwise. The hypotheses of each Lean
declaration determine precisely what is proved.

## From page 67 to Lean

The links below follow the table on page 67 in order. Each opens the
declaration at [commit `13dde7c1e8fa`](https://github.com/ChenFeiyu-hub/lean-formalizations/tree/13dde7c1e8fa7fe0f41c6f8f8518642619b80c12/projects/commutator-reversals),
the revision cited in the paper. The [build and audit run](https://github.com/ChenFeiyu-hub/lean-formalizations/actions/runs/52376867375)
used that same revision.

| Lean declaration | Result or required input |
| --- | --- |
| [`Beads.triple`](https://github.com/ChenFeiyu-hub/lean-formalizations/blob/13dde7c1e8fa7fe0f41c6f8f8518642619b80c12/projects/commutator-reversals/Reversals/LabelFormula.lean#L116) | Labelled sum (2.2) for a specified permutation |
| [`Trace.least`](https://github.com/ChenFeiyu-hub/lean-formalizations/blob/13dde7c1e8fa7fe0f41c6f8f8518642619b80c12/projects/commutator-reversals/Reversals/Trace.lean#L101) | Least distinguishing dimension in Proposition 2.1 |
| [`Examples.hit211`](https://github.com/ChenFeiyu-hub/lean-formalizations/blob/13dde7c1e8fa7fe0f41c6f8f8518642619b80c12/projects/commutator-reversals/Reversals/Check211.lean#L16) | Strict comparison (1.1) in $S_{211}$ |
| [`Runtime.six_cells`](https://github.com/ChenFeiyu-hub/lean-formalizations/blob/13dde7c1e8fa7fe0f41c6f8f8518642619b80c12/projects/commutator-reversals/Reversals/Groups.lean#L94) | What a successful six-cell check of Table 1 establishes |
| [`Cutoff.least_dim`](https://github.com/ChenFeiyu-hub/lean-formalizations/blob/13dde7c1e8fa7fe0f41c6f8f8518642619b80c12/projects/commutator-reversals/Reversals/Budget.lean#L82) | Minimum dimension budget at odd degree |
| [`Queries.arbitrary`](https://github.com/ChenFeiyu-hub/lean-formalizations/blob/13dde7c1e8fa7fe0f41c6f8f8518642619b80c12/projects/commutator-reversals/Reversals/Queries.lean#L145) | Optimal adaptive query cost on a fixed list |
| [`Crossings.counts`](https://github.com/ChenFeiyu-hub/lean-formalizations/blob/13dde7c1e8fa7fe0f41c6f8f8518642619b80c12/projects/commutator-reversals/Reversals/Correspondence.lean#L94) | Number of targets given the extremal and parity bounds |
| [`Inversion.invert`](https://github.com/ChenFeiyu-hub/lean-formalizations/blob/13dde7c1e8fa7fe0f41c6f8f8518642619b80c12/projects/commutator-reversals/Reversals/ListBound.lean#L115) | Finite inversion bound (7.3) |
| [`Grid.arithmetic_interval`](https://github.com/ChenFeiyu-hub/lean-formalizations/blob/13dde7c1e8fa7fe0f41c6f8f8518642619b80c12/projects/commutator-reversals/Reversals/Subsequences.lean#L127) | Full range of limiting arithmetic frequencies |
| [`Grid.law`](https://github.com/ChenFeiyu-hub/lean-formalizations/blob/13dde7c1e8fa7fe0f41c6f8f8518642619b80c12/projects/commutator-reversals/Reversals/Halves.lean#L115) | Count law under the discrepancy bounds in (B.3) |
| [`Grid.pair_tv`](https://github.com/ChenFeiyu-hub/lean-formalizations/blob/13dde7c1e8fa7fe0f41c6f8f8518642619b80c12/projects/commutator-reversals/Reversals/JointCount.lean#L29) | Joint count law under the bounded tests in Appendix B |
| [`Numerics.percentages`](https://github.com/ChenFeiyu-hub/lean-formalizations/blob/13dde7c1e8fa7fe0f41c6f8f8518642619b80c12/projects/commutator-reversals/Reversals/Numbers.lean#L44) | Bounds on the two constants in (1.9) that give 7.10% and 9.57% |
| [`Sampling.fourth_lower`](https://github.com/ChenFeiyu-hub/lean-formalizations/blob/13dde7c1e8fa7fe0f41c6f8f8518642619b80c12/projects/commutator-reversals/Reversals/Affinity.lean#L110) | Lower bound for distinguishing two periods given a Hellinger bound |
| [`Sampling.window_bound`](https://github.com/ChenFeiyu-hub/lean-formalizations/blob/13dde7c1e8fa7fe0f41c6f8f8518642619b80c12/projects/commutator-reversals/Reversals/Window.lean#L48) | Sampling error bound given deterministic inversion |

## 1. What is counted

[Counts](Reversals/Base/Counts.lean) and [Model](Reversals/Model.lean)
work with permutations of `Fin n`. The score of a legal sorted triple
is the number of ordered pairs with a **specified permutation** as
commutator. There is no class-size multiplier. `Scan.score_realized`
gives the cardinality statement and `Scan.score_eq` allows any
representative. `Scan.parity` identifies exactly the odd degrees with
positive score for a legal triple.

[Scan](Reversals/Scan.lean) defines a lower exit at threshold $q$ by
the existence of a strictly smaller competitor at $q$ and a strict
inequality in the other direction for every competitor at $q+1$.
The upper version reverses both inequalities. Use the feasibility and
ordinary-step conditions when reading these quantified statements as
comparisons of attained minima or maxima. In particular the universal
clause alone would hold on an empty final set. The ordinary lower
experiment imposes $j<q$ and $q+2\le\lfloor n/3\rfloor$.

* `Scan.two_cycles_impossible` gives the obstruction with two cycles.
  `Scan.unique_exit` and `Scan.tie_blocks` address nesting and equality.
* [StopRule](Reversals/StopRule.lean) proves the two rules using the
  largest first length in the less, equal and greater groups. The rules
  allow any spacing and any score.
* `Scan.ordinary_iff_hit` assumes odd $n$, odd second target length and
  the specified minimizers at the necessary thresholds. The asymptotic
  optimization needed for Proposition 2.5 and the parity reduction in
  Corollary 2.6 are proved in the paper.
* [Experiment](Reversals/Experiment.lean) defines the exact strict
  event on permutations for even $i\ge 2$, positive odd $d$ and offset
  $k\ge0$. The two opponents repeat $i+d+1+2k$ and $i+d+3+2k$.
  `exact_indices`, `legal` and `common_prefix` check the index ranges
  and the common initial multiplicity differences. The finite count
  uses every such triple, even at small degrees where the minimizer
  formula need not hold.

[Correspondence](Reversals/Correspondence.lean) gives the bijection
between successful labels and the targets of the full experiment.
`Crossings.Bounds` specifies the two comparisons at an odd degree. One
gives the minimum when the next even length is feasible. The other
excludes the remaining parities by a weak inequality against all later
competitors or against one competitor at the terminal threshold.
`Crossings.counts` counts targets without multiplicity. Neither a
minimum formula at threshold two nor uniqueness of the minima is needed.

## 2. Characters and a finite evaluator

The sources in [Base](Reversals/Base/) construct the character table
used by `frobenius` and `hook_expansion`. They include the regular
representation argument, permutation characters on words, a virtual
character construction with alternants, sign twist, dimensions and
the two-row identity for invariant subsets. In particular the final
formulas in [Model](Reversals/Model.lean) have no free table parameter.

For Proposition 2.1, [Ratio](Reversals/Ratio.lean) pairs ratios of
successive two-row dimensions. [Central](Reversals/Central.lean)
supplies the branching and rectangle bounds for shorter sides.
[Trace](Reversals/Trace.lean) proves `Trace.least` among all the
partition-indexed entries of the constructed table for equal signs,
odd $n$ and a first difference at length $i$ with $3i<n$. The value is

$$D_n(i)=\binom ni-\binom n{i-1}.$$

`Trace.minimizers` needs $3i+1<n$ for the uniqueness statement up to
transpose. At $3i=n-1$ the weaker lower bound remains in force.

### Observation budgets

[Cutoff](Reversals/Cutoff.lean) and [Budget](Reversals/Budget.lean)
prove the finite parts of Corollaries 1.5 and 1.6. The decoder knows
the target and must give the correct three-way comparison for every
permitted opponent. The set of relevant lengths consists of the first
length in each consecutive pair with different comparison signs,
including a change to or from equality. Its supremum is $J_n$, with
value zero for the empty set. `Cutoff.least` proves that $J_n$ is
the least length budget. `Cutoff.least_dim` proves the minimum
dimension budget $D_n(J_n)$ at odd degrees, with the value one when
$J_n=0$. The positive-index part uses `Trace.least`.

[Queries](Reversals/Queries.lean) and [Ordered](Reversals/Ordered.lean)
prove the two finite list formulas used in Corollary 1.7. With
arbitrary adaptive queries the price is the number of opponents minus
the largest comparison class. In order it is the maximum of $k+1$
over sign changes at $(k,k+1)$, again zero for the empty set. The
decision tree in `Queries.Plan` can query any cycle length and branch
on any answer. The lower bound follows the all-zero path.
[Report](Reversals/Report.lean) proves criterion (7.6) for a noisy
normalized score supplied in addition to the traces. The assumption
`Cutoff.Ordered` is that each list of scores is nondecreasing.
The proof allows closed error intervals and ties. The asymptotic
statements about these costs remain paper results.

### Evaluation

[Beads](Reversals/Beads.lean) and [LabelFormula](Reversals/LabelFormula.lean)
prove the labelled formula (2.2). Each cycle label chooses a start in
the staircase $n,n-1,\ldots,0$. If the shifted entries are $B_i$, its
contribution is zero on collisions and otherwise

$$\frac{\prod_i B_i!}{\prod_{i<j}(B_i-B_j)}.$$

The sign of the denominator matters. `Beads.triple` evaluates a
legal triple by this formula. [Cancellation](Reversals/Cancellation.lean),
[Factorial](Reversals/Factorial.lean) and [Fast](Reversals/Fast.lean)
cancel unchanged factors and justify integer division.
[Alternating](Reversals/Alternating.lean) shows that a collision after a
prefix makes the **sum** of the remaining assignments vanish. A single
continuation may still be nonzero. [Outside](Reversals/Outside.lean),
[Evaluate](Reversals/Evaluate.lean) and [Sparse](Reversals/Sparse.lean)
shorten the calculation. `Fast.sparse_certificate` connects a closed
integer calculation to `Scan.score`.

## 3. Finite examples and their trust boundary

[FiniteScan](Reversals/FiniteScan.lean) generates the entire candidate
set from inequalities. `candidates_exact` proves completeness.
[Examples](Reversals/Examples.lean) checks coverage and strict
comparisons using the concrete [input rows](Reversals/Values.lean).
`Evaluated` requires each row to be admissible and to agree with the
labelled sum. A proof of this property is stronger than an arithmetic
comparison of the supplied integers.

| Degree | Input rows | Direct kernel evaluation | Scope |
| --- | ---: | ---: | --- |
| 25 | 8 | 8 | `actual25` gives the difference. `minimum25` proves that $(6,8,11)$ uniquely minimizes at 6. |
| 41 | 17 | 17 | `actual41` and `minimum41` prove the spaced crossing and both minima. |
| 59 | 11 | 11 | `actual59`, `maximum59` and `mark59` prove the upper crossing, maxima and position bounds. |
| 211 | 66 | 3 | `hit211`, `mark211`, `precision211` and `least211` concern the three specified types or their pair of opponents. The global scan needs the other 63 entries. |
| 639 | 28 | 0 | `transfer639` proves the two allowed pairs $(s,q)=(1,210),(3,208)$ for the fixed target under `Evaluated rows639 639`. |

There are 39 direct evaluations in the 130-row input. Separately,
[Check141](Reversals/Check141.lean) verifies three further integers
from the definition and proves the direct event and its normalized
position. The sample at 141 makes no assertion about global optimality.

* [Table](Reversals/Table.lean), [Table25](Reversals/Table25.lean),
  [Table41](Reversals/Table41.lean), [Table59](Reversals/Table59.lean)
  and [Extremizers](Reversals/Extremizers.lean) supply the small-table
  certificates and transfer them to the permutation score.
* [Check211](Reversals/Check211.lean) uses the three independently
  reduced sums in [WitnessL](Reversals/WitnessL.lean),
  [WitnessT](Reversals/WitnessT.lean) and [WitnessR](Reversals/WitnessR.lean).
  The 187-bit threshold in `precision211` applies to separating that
  pair of normalized opponent values. It is not a universal precision
  bound. [Bridge](Reversals/Bridge.lean) identifies these three rows
  inside the table. `ordinary211` states the residual Boolean condition
  on exactly 63 entries.
* [Runtime](Reversals/Runtime.lean) memoizes factorials and row factors.
  [Verify](Reversals/Verify.lean) proves `Runtime.compute_eq` for all
  lengths and `Runtime.correct` for every table. Running [Recheck](Recheck.lean)
  checks the Boolean computations. The execution relies on the compiler
  and runtime. Those results are never inserted into a proof.

### Independent Python calculation

[check_values.py](check_values.py) evaluates the same labelled sum by
grouping equal starts and joining chains. Represent an occupied start
by its depth $u$ below $n$, and its final endpoint by $n+1+v$. A
single chain of total length $a=1+u+v$ contributes
$(-1)^u a\,u!\,v!$ after collapsing intermediate starts. Two such
chains with parameters $(u,v)$ and $(t,w)$ contribute the additional
factor

$$\frac{(1+v+t)(1+w+u)}{(u-t)(v-w)}.$$

A repeat among the remaining starts or final endpoints is excluded.
The factors follow by cancelling the unchanged Vandermonde entries.
Collapsing a chain of $s$ edges also produces the sign $(-1)^{s-1}$
from permuting the shifted entries. The implementation treats one,
two and three occupied starts and loops over label orders even when
lengths coincide. It checks divisibility and compares all digits.
At degree 25 it also evaluates the literal formula without grouping.
The grouping implementation is outside the Lean proof.

### The census at 211

[Population](Reversals/Population.lean) enumerates the full sorted
population. [Census](Reversals/Census.lean) proves the membership
criterion, that no triple is repeated, and that the integer column
equals the score of the corresponding permutation. The length 3,605
is checked in the kernel.

[Survey](Reversals/Survey.lean) is the executable classification of
the census. [Groups](Reversals/Groups.lean) proves that `checkCells`
on the computed table is equivalent to the six stated cardinalities.
[Adjacent](Reversals/Adjacent.lean) proves exact coverage of consecutive
opponents, no repetitions and a test list of length 6,545. In particular,
`Runtime.changed_exact` connects the exhaustive list to `Cutoff.Needs`.
[Demand](Reversals/Demand.lean) uses only the three certified integers
from (1.1) to prove $J_{211}\ge 62$ and the associated dimension lower
bound. It checks the exact value of $D_{211}(62)$ in the kernel.
The matching upper bounds in `Examples.budgets211` require
`Runtime.checkChanges (Runtime.input 211) = true`. The executable
checks both Boolean tests before it prints the census.

[census.py](census.py) computes every integer by the independent
grouping procedure above. It obtains the same classification for each
target by comparing all thresholds directly and by grouping ties,
using the two stopping rules. The expected lower row is $(1717,3,1)$
and the upper row is $(1751,59,5)$, leaving 69 endpoint cases. In the
adjacent experiment the 561 targets and 34 opponents give 6,545 tests.
Only $(i,j,t)=(56,61,62)$ changes the comparison. The command with
`--compare-lean` checks every decimal digit in the output of the
compiled Lean program. These classifications and equalities of the
full numerical arrays are runtime checks. Sorting the triples in
lexicographic order and writing one ASCII line `i,j,l,score` per
triple (LF, no header) gives the SHA-256 digest
`d1cdafa23d8bd3b1f60bd3767735778801e0db1a0e35f846eeac5bcf316c19c8`.

## 4. From moment estimates to a limiting law

The main entry point for the count law is Appendix B, Proposition B.1.
The experiment uses all positive odd degrees up to $X$, including
degrees with no legal indices. Write $P$ for the largest odd-exponent
power of two at most $X$. A `Grid.Track X P y` follows cutoffs with
$P\to\infty$ and $X/P\to y$.

[Grid](Reversals/Grid.lean) proves the residue counts and their
normalization. [Bands](Reversals/Bands.lean) controls the discarded
scales by an ordinary prefix. [Residues](Reversals/Residues.lean)
proves the strict endpoint rule for actual odd integers and connects the
interval test (5.7) to the cluster with multiplicity. [Arithmetic](Reversals/Arithmetic.lean)
then gives the tail limit on the integer grid. [Cluster](Reversals/Cluster.lean),
[Phase](Reversals/Phase.lean) and [PhaseLaw](Reversals/PhaseLaw.lean)
also compute the continuous law using Lebesgue measure. The arithmetic
frequency has exactly the subsequential limits

$$[463/48195,\;463/12852].$$

This is `Grid.arithmetic_interval`, with no estimate about commutators.

[Exceptional](Reversals/Exceptional.lean) lists the two additional
conditions needed for the actual count. For a fixed bulk cutoff $B$
and proposed mean $a$ they are

1. `Grid.BulkMoments`. For $r=1,3,5$, fixed $z\ge0$ and fixed positive
   $k$, the average over odd degrees of
   $\mathbf 1_{\{n\bmod6=r,\ n\le zP\}}\binom{R_n}{k}$ tends to
   $\min(y,z)a^k/(3y\,k!)$.
2. `Grid.Rare`. For each fixed $j$, the frequency of disagreement
   between the actual and ideal events of at least $j$ boundary
   points tends to zero.

`Grid.vanishing` removes the exceptional degrees using the moment of
order $k+1$. `Grid.derive` obtains `Experiment.Input` from these two
conditions. [Sieve](Reversals/Sieve.lean) proves the binomial sieve
with a fixed truncation before each limit. `Experiment.joint` gives
the joint atoms, and [Histogram](Reversals/Histogram.lean) gives
convergence of the sum in total variation. `Grid.limit` specializes to
the integral in (1.5). [Subsequences](Reversals/Subsequences.lean)
constructs explicit phase sequences and extracts a convergent phase
from any divergent sequence of cutoffs. `Grid.incidence_interval` and
`Grid.no_limit` use `Grid.Estimates`, which asks for the two hypotheses
on every track.

The bulk estimates in Sections 3, 4, 6 and 7 and the comparison with
the actual boundary in Section 5 are paper proofs. In particular the
formalized criterion does not establish the full marked Theorem 1.1.

[Halves](Reversals/Halves.lean) proves the reduction to (B.3).
For a prefix discrepancy $D(m)$ the condition `SmallBlocks D` means
$|D(m)-D(\lfloor m/2\rfloor)|=o(m)$. The theorem `Grid.bound`
gives the estimate $|D(m)|\le C_\epsilon+2\epsilon m$, which is
uniform in moving prefixes after normalization. `Grid.estimates`
therefore needs only the two estimates on half intervals in
`Grid.Blocks`. In particular the hypotheses do not involve a choice
of a limiting phase or an independence statement.
`Grid.law` then gives total variation convergence for the label count.

[OrdinaryLaw](Reversals/OrdinaryLaw.lean) controls every count
event when the comparisons of `Crossings.Bounds` hold at all
sufficiently large odd degrees. The discrepancy is at most the
number of possibly exceptional degrees divided by the size of the
sample space. `Grid.ordinary_law` and `Crossings.interval` transfer
the limit and incidence interval to the original threshold scan.

### Two counts and finite cells

[Bounded](Reversals/Bounded.lean) proves `Grid.event`. For an event
with the prescribed frequency on each half interval in each residue,
the error in replacing one boundary tail is at most the unweighted
error for that tail. [Cells](Reversals/Cells.lean) instead starts from
mixed binomial moments on half intervals for an arbitrary finite vector
of counts. `Cells.joint` derives its joint point probabilities with the
boundary count. The hypotheses on the vector involve only the interior
counts. Establishing those moments and tightness for the marked
processes is still required.

[Dual](Reversals/Dual.lean) defines the upper count directly by the
strict comparisons of permutation scores. `Experiment.upper_exact`
checks the target and threshold restrictions. In Proposition B.2 the
hypothesis `Grid.DualBlocks` requires two estimates on $(m/2,m]$.

1. For each fixed $(t,u)$ and residue $r=1,3,5$ modulo six, the
   discrepancy of the event $R_n=t,\ \widehat Z_n=u$ relative to
   $\pi_t\pi_u$ is $o(m)$, where $\pi$ is the Poisson mass. This
   joint input cannot be replaced by the two marginal frequencies.
2. For each fixed positive $j$ the number of mistakes at boundary
   tail $j$ is $o(m)$.

`Grid.three_counts` adjoins the boundary count to the two interior
counts. `Grid.two_counts` convolves the first two contributions.
[JointCount](Reversals/JointCount.lean) proves `Grid.pair_tv` for the
joint distribution of $(Z_n,\widehat Z_n)$ along any phase track.
The sum of absolute differences in its statement is twice the total
variation distance. The local signed estimates are proved in the text.

## 5. Other parts of the probability argument

* [Joint](Reversals/Joint.lean) gives a finite-dimensional independent
  Poisson limit from mixed binomial moments, including restricted weights.
  [Inversion](Reversals/Inversion.lean) and [ListBound](Reversals/ListBound.lean)
  prove the finite subset inversion inequality (7.3).
* [Trials](Reversals/Trials.lean) and [RareLimit](Reversals/RareLimit.lean)
  prove a recurrence and a joint limit for categorical arrays with at most
  one mark per gap. [Transfer](Reversals/Transfer.lean) applies the
  finite-list bound given explicit approximation errors and bracketing
  reference arrays.
* [Intensity](Reversals/Intensity.lean) and [Mesh](Reversals/Mesh.lean)
  establish the geometric normalization, mesh identity, integral
  coefficient $1/162$ and identities for the critical window. They
  do not supply the uniform distribution estimates for the centres.
* [Signed](Reversals/Signed.lean) and [Marks](Reversals/Marks.lean) prove
  shell encoding, stability, lengths and the binomial splitting identity.
  [Spacing](Reversals/Spacing.lean) uses explicit ordering, interlacing
  and no-tie hypotheses in `Spacing.Path`. [Boundary](Reversals/Boundary.lean)
  proves the return rules in the ideal bands. The approximation and
  tightness needed for the marked limits remain analytic steps.
* [ModFour](Reversals/ModFour.lean) and [Separation](Reversals/Separation.lean)
  recover the generating function at the imaginary unit from two
  frequencies, classify the seven leading complex values and compare
  the distances after fitting phase. The analytic window estimates
  and asymptotic risk calculation in Sections 11–13 are paper results.

### Finite sampling arguments

[Sampling](Reversals/Sampling.lean) constructs the product law of $m$
draws from a finite alphabet. The exact variance identity for an event
of probability $p$ is $mp(1-p)$ for its centred total. A deterministic
decoder that is correct within distance $\delta$ in each of the two
event frequencies has error at most $1/(2m\delta^2)$. The events may
overlap. [Window](Reversals/Window.lean) uses the actual counts at a
uniformly sampled degree in a nonempty finite window. The theorem
`Sampling.window_bound` specializes the decision bound to (1.16),
obtaining (13.10) under the deterministic tolerance of Theorem 1.8.

[Affinity](Reversals/Affinity.lean) proves multiplication of affinity
and a lower bound on the sum of two testing errors for **any** decoder
of the full sample. For distinct periods, squared Hellinger difference
$\sum_i(\sqrt{p_i}-\sqrt{q_i})^2\le 2C/L^4$, $C/L^4\le 1/2$ and
$m\le D L^4$, `Sampling.fourth_lower` gives the positive bound
$\exp(-4CD)/2$ of (13.4). Here $L>0$ and $C\ge0$.

[Testing](Reversals/Testing.lean) proves a sufficient weighted error
estimate for the Hellinger bound, the product-law perturbation bound
and `Sampling.lower_with_error`. The two proxy laws may have zeros.
To apply these results to the asymptotic sampling theorem one still
needs the deterministic inverse rule, the window approximation, the
bounds on the expansion coefficients and the paired intervals in the
paper. The one-event obstruction and the Gaussian risk formula are
outside the formal verification.

### Independent check of the percentages

[Quadrature](Reversals/Quadrature.lean) proves convexity and both
integration inequalities. [Fixed](Reversals/Fixed.lean) and
[LogScale](Reversals/LogScale.lean) bound the errors of the integer
logarithm calculation. [Integral](Reversals/Integral.lean) and
[Numbers](Reversals/Numbers.lean) sum 640 cells in the kernel. They
prove $0.063957319<\Lambda<0.063958521$ and the strict enclosures
$(0.070965,0.070968)$ and $(0.095747,0.095750)$ for the two constants.
`Numerics.percentages` is unconditional. `Numerics.limits` explicitly
requires the analytic estimates to identify the constants with the
extreme frequencies for actual commutator counts.

## 6. Exact observations at one degree

`observation_even` and `observation_odd` connect the two statistics of
Section 14 to the commutator count. `rival` proves the initial
restriction on arbitrary competitors in Appendix A.
`conjectureA` is a proposition about equal observations at the same
degree. No proof depends on it. The simultaneous identification theorem
and the remaining analytic arguments in Appendix A are outside the
formalization.

## 7. Proof audit

[Audit.lean](Audit.lean) walks the modules from the root and both
library directories, compares them with the import closure and traverses
the axiom dependencies of every logical declaration, including private
and generated ones. It rejects a new postulate or a dependency outside
`propext`, `Classical.choice` and `Quot.sound`. Compiler-generated runtime
entries are counted separately. The workflow also scans the source
files for proof shortcuts. Printed theorem counts include auxiliary
declarations generated by Lean and are not counts of paper results.
