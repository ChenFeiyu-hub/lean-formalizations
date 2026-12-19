# Lean formalizations

Selected proofs and computational certificates for work by Feiyu Chen.
Each project is a self-contained Lake package with a pinned Lean version.
Use the project directory as your editor workspace.

| Project | Main results in Lean | Version |
| --- | --- | --- |
| [Completing Two Partial Matchings across a Cut](projects/partial-matchings/) | Minimum cost at 2:3:5, optimal layers, labelled counts and prescribed partners | Lean 4.19.0 |

## Reproduce a proof

Install [Elan](https://github.com/leanprover/elan) or the project's exact Lean toolchain.
For the partial matching project, run the following from the repository root.

```sh
cd projects/partial-matchings
lake build
lake env lean -DwarningAsError=true Audit.lean
```

The [proof guide](projects/partial-matchings/README.md) maps the manuscript to declarations
and lists the mathematical hypotheses that remain outside the formalization.
For a reproducible citation, record the project path and the full Git commit ID.

## License

The code and accompanying documentation in this repository use the [MIT License](LICENSE).
The manuscript is distributed separately.
