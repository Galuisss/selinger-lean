# Order completeness of the untyped lambda calculus

[![Lean CI](https://github.com/Galuisss/selinger-lean/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/Galuisss/selinger-lean/actions/workflows/lean.yml)

Every consistent lambda theory, with arbitrary constants, is the exact equational theory of a nontrivially ordered lambda model. The model can contain any prescribed poset. Its universally valid term inequalities are precisely the equations of the theory.

The formalization uses Lean 4.36.0 and imports only `Init`. Start with the [theorem statements](Selinger.lean) or the [single-file proof](OrderCompleteness.lean).

## Verification

With the pinned toolchain installed, the single-file proof can be checked directly.

```sh
lean -DwarningAsError=true OrderCompleteness.lean
```

To build the modules, audit the assumptions, and replay the declarations with the Lean kernel, run

```sh
lake build --wfail
lake env lean -DwarningAsError=true Audit.lean
lake env leanchecker --fresh Selinger
```

`python3 standalone.py` regenerates the single-file proof from the modules and the audit. The required axioms for the main theorem are `propext`, `Classical.choice`, and `Quot.sound`. The finite-chain theorem uses only `propext` and `Quot.sound`.

CI checks all safe project declarations and their transitive dependencies with the Lean kernel and Nanoda. To reproduce this check in Bash, run

```bash
lake env lean -DwarningAsError=true ExportRoots.lean > .lake/roots
mapfile -t roots < .lake/roots
lake env leanexport Selinger -- "${roots[@]}" > .lake/proofs.ndjson
lake env leanchecker --from-export .lake/proofs.ndjson
lake env nanoda_bin nanoda.json < .lake/proofs.ndjson
```

## Theorems

All names are in the `Selinger` namespace.

| Declaration | Statement |
| --- | --- |
| `noChain` | Pointwise Hagemann–Mitschke equations of any finite length force a combinatory algebra to be a singleton. |
| `extension` | Any nontrivial combinatory algebra embeds as an antichain in an ordered extension that also embeds any given poset and preserves all identities with coefficients. |
| `plotkin` | If the original algebra is extensional, the extension can be extensional with the pointwise order and a strict pair. |
| `realize` | Any poset embeds in a lambda-ordered model realizing a specified consistent lambda theory exactly. |
| `order_complete` | The model can be required to have two distinct comparable elements. |
| `closed_order_complete` | The corresponding result for a theory presented by closed equations. |

## Proof map

1. [Basic](Selinger/Basic.lean) defines combinatory algebras by the K and S equations and constructs fixed points with parameters. [HM](Selinger/HM.lean) numbers the ternary operations from zero. A chain of length n contains n operations.
2. [Codes](Selinger/Codes.lean), [Selectors](Selinger/Selectors.lean), and [Merge](Selinger/Merge.lean) synchronize two fixed-point selectors. The inner calls in `Sync.join` receive exactly the same composition code. [Collapse](Selinger/Collapse.lean) uses this identity to equate any two elements.
3. [Walk](Selinger/Walk.lean) and [Polynomial](Selinger/Polynomial.lean) extract a forbidden chain from any failure to reflect the prescribed order. [Extension](Selinger/Extension.lean) takes the quotient by mutual reachability. [LambdaOrder](Selinger/LambdaOrder.lean) uses fresh variables to lift pointwise inequalities to abstractions.
4. [Syntax](Selinger/Syntax.lean) defines de Bruijn terms and derives substitution closure from beta and congruence. [OpenModel](Selinger/OpenModel.lean) verifies the Meyer–Scott condition in the open term model. [Semantics](Selinger/Semantics.lean) proves the interpretation laws, monotonicity, and exactness. [Closed](Selinger/Closed.lean) connects derivability on closed terms to the open presentation.

The questions are posed in [Plotkin, *On a Question of H. Friedman*](https://homepages.inf.ed.ac.uk/gdp/publications/Friedman.pdf) and [Selinger, *Order-Incompleteness and Finite Lambda Reduction Models*, §3](https://www.mathstat.dal.ca/~selinger/papers/cmaa.pdf).
