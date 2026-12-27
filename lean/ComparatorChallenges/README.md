# [Comparator](https://github.com/leanprover/comparator) challenge

[GNRS.lean](GNRS.lean) states the theorem using Mathlib alone, with `sorry` in place of the proof. Comparator checks that the library proves exactly this statement with only the permitted axioms. A reader then needs to trust the statement in this one short file, along with Lean, Mathlib and Comparator.

Install `comparator`, `landrun`, and `lean4export`, and make them available on `PATH`.
Then, from `lean/`:

```sh
lake exe cache get
lake env comparator ComparatorChallenges/GNRS.json
```
