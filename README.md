# Lean formalizations

Formal proofs and reproducible calculations for work by Feiyu Chen.

## [Reversals of commutator counts in symmetric groups](projects/commutator-reversals/)

For a fixed permutation, count the ordered pairs that have it as
commutator. How often does deleting the shortest allowed cycle length
reverse a comparison with a fixed target?

The [Lean 4.19.0 project](projects/commutator-reversals/) covers the
character formula, the least dimension of a distinguishing trace, finite
examples, arithmetic clusters, a criterion for convergence of the count
law, rigorous bounds on the limiting percentages and finite sampling
bounds for period recovery. The
[proof guide](projects/commutator-reversals/GUIDE.md) separates the
results proved in Lean from the analytic hypotheses and runtime checks.

Open the project directory as the Lake workspace. With
[Elan](https://github.com/leanprover/elan) installed, run

```sh
cd projects/commutator-reversals
lake exe cache get
lake build
lake env lean -DwarningAsError=true Audit.lean
```

The [verification workflow](.github/workflows/commutator-reversals.yml)
uses a smaller mathlib cache download and builds the examples in stages.

The code and documentation are distributed under the [MIT License](LICENSE).
The manuscript is distributed separately.
