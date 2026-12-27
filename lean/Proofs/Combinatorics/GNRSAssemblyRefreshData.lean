module

public import Proofs.Combinatorics.GNRSAssemblyAuxiliary
public import Proofs.Combinatorics.GNRSAssemblyScheduleRoute

/-!
# Specification of the prepared separator law

In §8 of `Papers/gnrs-article.tex`, the slot tables at an original bag
are the ones passed down by its parent station. Use the nonroot bags
to index their incoming stations. The root table already includes its
singleton update. A terminal singleton only tests its own vertex, so
the last original bag supplies that bit.
-/

@[expose] public section

noncomputable section
namespace GNRS.Assembly.Slots
open SimpleGraph Problem

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {n m : ℕ}

/-- A deterministic preparation, with entries already divided by the
list constant. S records exactly the slots available for each redraw. -/
structure Prepared (T : Decomposition G n) (M : ℝ) (h : V → ℝ) (d : V → V → ℝ)
    (F : Fin (n+1) → Fin m → V → ℝ) (S : Fin (n+1) → Finset (Fin m)) : Prop where
  /-- All positive and negative levels fit in a common interval. -/
  room : ∀ b, Room M h (F b)
  /-- A contraction on every slot. -/
  lip : ∀ b i x y, |F b i x - F b i y| ≤ d x y
  /-- The same update respects both orders on the adhesion. -/
  move : ∀ b, b ≠ 0 →
    Averaged (T.input b) (S b) (plus h (F (T.parent b))) (plus h (F b)) ∧
    Averaged (T.input b) (S b) (minus h (F (T.parent b))) (minus h (F b))

/-- The frozen threshold inequality for every eligible branch in one
law L. Only the plus sign is needed by the two tests. The first station
may update p and all subsequent stations through u must leave it alone. -/
def Carries (T : Decomposition G n) (M : ℝ) (h : V → ℝ)
    (F : Fin (n+1) → Fin m → V → ℝ) (S : Fin (n+1) → Finset (Fin m))
    (L : Law V) : Prop :=
  ∀ i j, ∀ t u : ℕ, 0 < t → t ≤ u → t ≤ (T.chain i).depth → u ≤ (T.chain i).depth + 1 →
    ¬ T.Below j ((T.chain i).node t) → ∀ y ∈ T.bag j,
    ∀ z ∈ T.bag ((T.chain i).node (min u (T.chain i).depth)),
    ∀ p : Fin m, (∀ a, t < a → a ≤ u → a ≤ (T.chain i).depth → p ∉ S ((T.chain i).node a)) →
    let f := plus h (F ((T.chain i).node t)) p
    ∃ b ∈ insert (-M) (insert M (((T.input ((T.chain i).node t)).toFinite.toFinset).image f)),
      |f z - b| ≤ 2 * m * L.cost y z
end GNRS.Assembly.Slots
