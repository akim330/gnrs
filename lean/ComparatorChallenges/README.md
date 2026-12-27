# [Comparator](https://github.com/leanprover/comparator) challenge

[GNRS.lean](GNRS.lean) states two theorems using Mathlib alone, with `sorry` in place of the proofs: `GNRS.gnrs`, and `GNRS.Family.gnrs_family` for proper minor-closed families with edge lengths of zero allowed. Comparator checks that the library proves exactly these statements with only the permitted axioms. A reader then needs to trust the statements in this one short file, along with Lean, Mathlib and Comparator.

Install `comparator`, `landrun`, and `lean4export`, and make them available on `PATH`.
Then, from `lean/`:

```sh
lake exe cache get
lake env comparator ComparatorChallenges/GNRS.json
```
