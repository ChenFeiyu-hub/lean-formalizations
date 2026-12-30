# Lean formalizations

Formal proofs and reproducible calculations for work by Feiyu Chen.

## [Reversals of commutator counts in symmetric groups](projects/commutator-reversals/)

*Extremal cycle types, Poisson limits and statistical recovery*

**[Read the paper (PDF, 68 pages)](papers/commutator-reversals.pdf)** · [Download PDF](https://github.com/ChenFeiyu-hub/lean-formalizations/raw/refs/heads/main/papers/commutator-reversals.pdf) · [Lean project](projects/commutator-reversals/) · [Proof guide](projects/commutator-reversals/GUIDE.md)

For a fixed permutation $\sigma$ in $S_n$, count the ordered pairs
$(x,y)$ with $xyx^{-1}y^{-1}=\sigma$. Among types with three cycles,
how often does raising the shortest allowed cycle length by one push
the minimum count past that of a fixed target?

### From the paper to Lean

Start with the [opening comparison in degree 211](projects/commutator-reversals/Reversals/Check211.lean)
or use the [index of all 14 declarations on page 67](projects/commutator-reversals/GUIDE.md#from-page-67-to-lean)
to open the corresponding lines in the exact revision cited by the paper.

The Lean 4.19.0 project covers the character formula, the least dimension
of a distinguishing trace, finite examples, arithmetic clusters, a
criterion for convergence of the count law, bounds on the limiting
percentages and finite sampling bounds for period recovery. The
[proof guide](projects/commutator-reversals/GUIDE.md) distinguishes formal proofs,
analytic hypotheses and runtime checks.

### Reproduce the checks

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

### License

The [MIT License](LICENSE) covers the code and its documentation.
The paper is excluded from that license.
