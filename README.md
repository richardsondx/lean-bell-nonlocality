# lean-bell-nonlocality

[![Lean](https://github.com/richardsondx/lean-bell-nonlocality/actions/workflows/lean.yml/badge.svg)](https://github.com/richardsondx/lean-bell-nonlocality/actions/workflows/lean.yml)
[![Lean 4](https://img.shields.io/badge/Lean-v4.36.0-blue)](https://github.com/leanprover/lean4/releases/tag/v4.36.0)
[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)](https://opensource.org/licenses/MIT)


Bell nonlocality in Lean. The library builds the finite local hidden variable class in Lean: a finite type of hidden variables, a probability distribution over it, and response functions for two parties with values in [-1, 1]. It proves the CHSH bound |S| <= 2 for that class, that each correlator lies in [-1, 1], and the deterministic GHZ sign obstruction for three parties. It states the quantum side, the Tsirelson bound and the GHZ quantum values, as recorded schema forms with named parameters. No quantum state and no observable is built. Bell proposed the original inequality in 1964. Clauser, Horne, Shimony, and Holt gave the four correlator form in 1969. Lean checks every theorem.

## Part of Physics in Lean

This project is part of [Physics in Lean](https://github.com/richardsondx/physics-in-lean). Physics in Lean builds the Lean libraries that physics needs. Lean checks every definition in the program.

## Where it sits

| **UPSTREAM** · [Mathlib](https://github.com/leanprover-community/mathlib4) ↑ |
| --- |
| Mathlib gives the base: manifolds, analysis, and algebra. This project builds on that base. |
| **THIS PROJECT** |
| A Tier 1 pilot. It builds on Mathlib v4.36.0. It states its problems at the level of the finite local model: hidden variables, a distribution, and bounded response functions. Mathlib holds one algebraic CHSH file at star ring level. This pilot builds the probability level class, which that file does not hold. |
| **ADJACENT** · [Physlib](https://github.com/leanprover-community/physlib) → · [CSLib](https://github.com/leanprover/cslib) → |
| Physlib is the community physics library in Lean. CSLib is the community computer science library in Lean. This project is separate from both. Physlib holds zero files in this field. |

## Status

Pilot done. Tier 1, 2 Dec 2026, independent checker verdict v01.

Audit, 2 Dec 2026: CHSH 0 files in Physlib, 2 in Mathlib. Tsirelson 0 and 1. Cirelson 0 and 0. Nonlocality 0 and 0. GHZ 0 and 0. Mermin 0 and 0. CGLMP 0 and 0. Werner 0 and 1. Hidden variable 0 and 1. Bell 0 and 4. The Mathlib CHSH count is one real file, Mathlib/Algebra/Star/CHSH.lean, plus one linter file that names the module. In that file the CHSH bound holds for an IsCHSHTuple in a commutative ordered real algebra, and the Tsirelson bound holds for general ordered star real algebras. An IsCHSHTuple is four self-adjoint involutions with each A element commuting with each B element. Both bounds are one-sided order inequalities, not absolute value bounds. The Tsirelson and hidden variable counts are that same file. The Bell count is that file, the Bell numbers file in combinatorics, and two divided powers files that use Bell numbers. The Werner count is a Banach space bibliography entry for Harmand, Werner, and Werner. No Mathlib file holds a local hidden variable model, correlators as averages, a GHZ file, or a Werner state.

## What Lean has checked

Six named theorems, all inside the axiom allowlist. Each one depends on exactly these axioms: propext, Classical.choice, Quot.sound.

- `abs_add_abs_sub_le_two` in [lean/BellNonlocality.lean](lean/BellNonlocality.lean): for b0 and b1 in [-1, 1], |b0 + b1| + |b0 - b1| <= 2.
- `chsh_pointwise` in [lean/BellNonlocality.lean](lean/BellNonlocality.lean): the pointwise CHSH bound, |a0 * b0 + a0 * b1 + a1 * b0 - a1 * b1| <= 2 for values in [-1, 1].
- `correlator_abs_le_one` in [lean/BellNonlocality.lean](lean/BellNonlocality.lean): each correlator of a finite local model lies in [-1, 1].
- `chsh_classical` in [lean/BellNonlocality.lean](lean/BellNonlocality.lean): the CHSH bound |S| <= 2 for each finite local hidden variable model, proved in the stated classical class.
- `ghz_product_one` in [lean/BellNonlocality.lean](lean/BellNonlocality.lean): for three parties with response squares 1, the product of the four triple products is 1.
- `ghz_no_local_sign_pattern` in [lean/BellNonlocality.lean](lean/BellNonlocality.lean): no such deterministic assignment gives the four triple products the GHZ sign pattern (+1, +1, +1, -1).

Two statements sit in the same file, stated and not proved:

- `TsirelsonBoundStatement`: a recorded schema form of the Tsirelson bound class over the recorded class, Tsirelson 1980, also spelled Cirel'son. `QuantumCorr` is an unconstrained parameter, a predicate on correlator functions. Nothing in this file ties it to a quantum model. It is meant to mark the correlator functions a quantum model gives, but it can be any predicate at all. The schema says each such function has CHSH value at most 2 * sqrt 2 in absolute value. The Hilbert space observable layer is the GAP step.
- `GHZQuantumStatement`: a recorded schema form of the GHZ quantum value class over the recorded class, Greenberger, Horne, and Zeilinger 1989, and Mermin, Extreme quantum entanglement in a superposition of macroscopically distinct states, Physical Review Letters 65 (1990). `GHZRealizable` is an unconstrained parameter, a predicate on triple correlator functions. Nothing in this file ties it to a quantum model. It is meant to mark the triple correlator functions the GHZ state gives, but it can be any predicate at all. The schema says each such function takes the sign pattern (+1, +1, +1, -1) and has Mermin value 4. No quantum state is built.

Lean exits 0, no sorry, no admit.

## What this project covers

- The finite local hidden variable class: distribution, response functions, correlators.
- The pointwise CHSH bound and the sum bound it rests on.
- The correlator bound, each correlator in [-1, 1].
- The CHSH bound |S| <= 2 for the finite local class.
- The deterministic three party algebra: the GHZ product identity and the sign obstruction.
- Recorded schema forms, in Lean, of the Tsirelson bound class and the GHZ quantum value class.

## What this project does not claim

- It does not prove the Tsirelson bound. That bound is stated as a recorded schema form only.
- It does not prove the GHZ quantum values. The sign pattern and the Mermin value 4 are stated as a recorded schema form only.
- It does not build a quantum state, an observable, or a Hilbert space model in Lean. GAP.md names those steps.
- It does not prove the CHSH bound for general local models with infinite hidden variable spaces. The proved class is the finite class.
- It does not claim any open problem as proved.

Those items stay open. See [GAP.md](GAP.md).

## How to build and check it

Baseline: Lean v4.36.0, Mathlib v4.36.0.

```bash
lake build BellNonlocality
```

Exit 0, no sorry. The check script in the expansion kit compiles lean/BellNonlocality.lean against the pinned Mathlib and prints the axioms.

Every file must pass with exit 0. Every file must have no sorry. Every file may use only three axioms: propext, Classical.choice, and Quot.sound.

## The rules

- Every item needs Lean exit 0, no sorry, and only three axioms: propext, Classical.choice, and Quot.sound.
- A definition with no theorem is a definition. We label a theorem about algebra as algebra.
- We claim no proof unless Lean checks it. Each gap file lists every hypothesis with no Lean proof. For each one, it names the paper and theorem that prove it in mathematics. If no paper proves it, the file says `open`.
- AI tools draft the Lean code. Lean checks every claim. An independent judge pass checks each claim against the files. A human approves each push.

## Prior work

Physlib holds zero files for CHSH, Tsirelson, GHZ, Mermin, CGLMP, Werner states, and nonlocality. Mathlib holds one algebraic file, Mathlib/Algebra/Star/CHSH.lean. In that file the CHSH bound holds for an IsCHSHTuple in a commutative ordered real algebra: a CommRing with a StarOrderedRing structure, an Algebra over the reals, and an IsOrderedModule structure over the reals. The Tsirelson bound in that file holds for general ordered star real algebras. An IsCHSHTuple is four self-adjoint involutions with each A element commuting with each B element. Both bounds are one-sided order inequalities, not absolute value bounds. That file states the result in star algebra form to avoid the physics and probability language, by its own header. It holds no local hidden variable model and no correlators as averages. This project builds that probability level class and proves its CHSH bound. The audit is in the expansion run workspace, file evidence/audit-v3.txt.

## Citing the project

To cite this library, use:

```bibtex
@misc{lean-bell-nonlocality,
  author = {Dackam, Richardson and the Physics in Lean community},
  title = {lean-bell-nonlocality: Bell nonlocality in Lean},
  year = {2026},
  publisher = {GitHub},
  journal = {GitHub repository},
  howpublished = {\url{https://github.com/richardsondx/lean-bell-nonlocality}},
}
```

Cite the hub for the program as a whole. Cite this repo for this library only.

## Author

Richardson Dackam, independent researcher, Toronto, Canada.
LinkedIn: https://linkedin.com/in/richardsondx
X: https://x.com/RichardsonDx

## License

MIT. See LICENSE.
