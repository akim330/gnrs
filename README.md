# The GNRS conjecture

This repository contains a proof of the Gupta–Newman–Rabinovich–Sinclair (GNRS) conjecture and a complete, end-to-end Lean 4 formalization. The final Lean theorem, `GNRS.gnrs`, assumes no unproved hypotheses, contains no `sorry`, and uses only Lean's three standard axioms (`propext`, `Classical.choice` and `Quot.sound`). Every result it relies on, including the version of the graph minor structure theorem it needs, is proved in this repository or in Mathlib.

**Theorem (GNRS).** For every finite graph $H$ there is a constant $C_H$ such that the shortest-path metric of every finite connected graph without an $H$ minor, with arbitrary positive real edge lengths, embeds into a finite-dimensional real $\ell_1$ space with distortion at most $C_H$.

## Contents

- [Paper (PDF)](preprints/The-GNRS-conjecture-via-prescribed-heights-December-27-2026/paper.pdf) and its [source and citation](preprints/The-GNRS-conjecture-via-prescribed-heights-December-27-2026/).
- [Lean library](lean/README.md), with the final theorem [`GNRS.gnrs`](lean/Proofs/Combinatorics/GNRSTheorem.lean), the stronger [`GNRS.prescribed_heights`](lean/Proofs/Combinatorics/GNRSHeightTheorem.lean) and the [definitions it uses](lean/Proofs/Combinatorics/GNRSProblem.lean).
- [What the Lean theorem says](lean/docs/gnrs.md), written for checking it against the paper.
- [Comparator challenge](lean/ComparatorChallenges/README.md), a short statement of the theorem that depends on Mathlib alone.
- [Manuscript map](CONTENTS.md) and [history](history.md).

The layout follows [openai/math](https://github.com/openai/math).

## Licenses

The Lean code is under [Apache 2.0](LICENSE). The manuscript is under [CC BY 4.0](preprints/The-GNRS-conjecture-via-prescribed-heights-December-27-2026/LICENSE.md). OpenAI's files remain under their own [Apache 2.0 license](Research/Sources/OpenAI-Planar/LICENSE). See [NOTICE](NOTICE).
