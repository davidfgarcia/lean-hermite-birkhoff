# Lean formalizations of results on Hermite–Birkhoff data and moving least squares

This repository contains Lean 4 statements and machine-checked proofs of results from the paper

> David Figueiras-Garcia, *Exact reproduction of Hermite–Birkhoff data by singular-weight moving least squares*, [arXiv:2612.08061v2](https://arxiv.org/abs/2612.08061v2).

The code, exact verification scripts, results and figures for the paper are in a separate repository, [public-hermite-birkhoff](https://github.com/davidfgarcia/public-hermite-birkhoff), under its own licence, PolyForm Noncommercial 1.0.0.

Each folder is a complete Lean project. It can be checked without the others. The numbers of the results are those of version 2 of the paper.

The last column gives each folder's entry in the [Palomar registry](https://palomar-registry.org), or its status there.

| Folder | Results in the paper | Subject | Palomar |
| --- | --- | --- | --- |
| [hermite-data](hermite-data) | Corollaries 4.7 and 4.12 | Exact reproduction and sharpness of classical Hermite data | [PALOMAR-2027-01-01-000262](https://palomar-registry.org/entry.html?id=PALOMAR-2027-01-01-000262) |
| [error-formula](error-formula) | Theorem 4.1, Theorem 4.4, Corollary 4.5, Theorem 4.6, Proposition 4.10 | Exact reproduction and finite error expansions for Hermite–Birkhoff data by singular-weight moving least squares | In review |
| [when-each-condition-is-needed](when-each-condition-is-needed) | Theorem 4.13, Theorem 4.14, Proposition 4.18, Proposition 4.19 | Frozen-minimizer error formulas and exact reproduction in singular-weight moving least squares | In review |
| [convergence](convergence) | Theorem 6.1 (Convergence) | Uniform derivative convergence for singular-weight moving least squares with Hermite–Birkhoff data | In review |
| [counterexamples-and-completion](counterexamples-and-completion) | Propositions 5.1, 5.2 and 5.3 | Counterexamples and completion for Hermite–Birkhoff moving least squares | In review |
| [worked-examples](worked-examples) | Examples 4.20 and 4.23 | Exceptional exact reproduction and failure of generic necessity in singular-weight moving least squares | In review |

In each folder, `Challenge.lean` contains the statements, `Solution.lean` the proofs, `README.md` an explanation in ordinary mathematical language, and `formalization.yaml` the sources and how the work was made.

To check a folder, run this inside it:

```
lake exe cache get
lake build
lake comparator
```

The last command compares the proofs with the statements in a sandbox. It needs Linux with bubblewrap.

## Licence

Copyright (c) 2026 David Figueiras-Garcia. Released under CC-BY-NC-4.0. See [LICENSE](LICENSE). This licence does not cover the paper or the paper's code repository named above.
