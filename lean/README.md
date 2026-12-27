# Lean formalization

The final theorem is `GNRS.gnrs` in [GNRSTheorem.lean](Proofs/Combinatorics/GNRSTheorem.lean). It has type `GNRS.Problem.Conjecture`, defined in [GNRSProblem.lean](Proofs/Combinatorics/GNRSProblem.lean), and no hypotheses. [docs/gnrs.md](docs/gnrs.md) explains the statement. The stronger prescribed-heights theorem is `GNRS.prescribed_heights` in [GNRSHeightTheorem.lean](Proofs/Combinatorics/GNRSHeightTheorem.lean). The library contains these two files and everything they import, 1,450 files and about 176,000 lines, and depends only on Mathlib.

## Building

Lean 4.36.0 and the Mathlib revision are pinned in [lean-toolchain](lean-toolchain) and [lake-manifest.json](lake-manifest.json). With [elan](https://github.com/leanprover/elan) installed, run from this directory:

```sh
lake exe cache get
lake build
```

`GNRSTheorem.lean` prints the axioms of the final theorem. To print them again:

```sh
printf 'import Proofs\n#print axioms GNRS.gnrs\n#print axioms GNRS.prescribed_heights\n' > /tmp/axioms.lean
lake env lean /tmp/axioms.lean
```

The expected axioms for both are `propext`, `Classical.choice` and `Quot.sound`. See the [Comparator instructions](ComparatorChallenges/README.md) for a check that does not rely on reading the library's own definitions.

## Paths in comments

The Lean files are byte-for-byte copies from the working repository, so their comments use its paths.

| Path in a comment | Here |
| --- | --- |
| `Papers/gnrs-article.tex` | [build/main.tex](../preprints/The-GNRS-conjecture-via-prescribed-heights-December-27-2026/build/main.tex) |
| `Research/Sources/OpenAI-Planar` | [Research/Sources/OpenAI-Planar](../Research/Sources/OpenAI-Planar) |
| Other `Research/*.md` | Working notes, not included. |

Some comments describe the state of the proof when the file was written and call a later theorem a remaining hypothesis. The type of `GNRS.gnrs` and its axioms are what count.
