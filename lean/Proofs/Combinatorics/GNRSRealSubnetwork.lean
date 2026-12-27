import Proofs.Combinatorics.GNRSRealGaps

/-!
# The charts of a finite subdivision

The ambient metric space stays fixed. Each new edge runs along the
corresponding interval of an old chart, in the direction given by
the traversal. In particular the lengths of the new edges are the
actual distances between the consecutive points in the old space.
-/

noncomputable section
namespace GNRS.Trace.Tight
open SimpleGraph

variable {V : Type*} {G : SimpleGraph V} (T : Tight G) [Fintype V]
  {S : Finset T.Point} {x y : S}

/-- A new edge has a unique uphill chart. Use it forwards or backwards
according to the requested endpoints. -/
def subpath (S : Finset T.Point) (x y : S) (t : ℝ) : T.Point := by
  classical
  exact if hx : Nonempty (T.Gap S x y) then (Classical.choice hx).run t
    else if hy : Nonempty (T.Gap S y x) then
      (Classical.choice hy).run (dist x.val y.val - t)
    else x.val

lemma subpath_up (a : T.Gap S x y) :
    T.subpath S x y = a.run := by
  funext t
  rw [subpath, dite_eq_left (show Nonempty (T.Gap S x y) from ⟨a⟩),
    Subsingleton.elim (Classical.choice (show Nonempty (T.Gap S x y) from ⟨a⟩)) a]

lemma subpath_down (a : T.Gap S x y) (t : ℝ) :
    T.subpath S y x t = a.run (dist x.val y.val - t) := by
  have h : ¬ Nonempty (T.Gap S y x) := fun ⟨b⟩ => a.rising.not_gt b.rising
  rw [subpath, dite_eq_right h, dite_eq_left (show Nonempty (T.Gap S x y) from ⟨a⟩),
    Subsingleton.elim (Classical.choice (show Nonempty (T.Gap S x y) from ⟨a⟩)) a,
    dist_comm]

lemma subpath_start (e : (T.subdivision S).Adj x y) : T.subpath S x y 0 = x.val := by
  rcases e with h | h <;> obtain ⟨a⟩ := h
  · rw [T.subpath_up a, a.start]
  · rw [T.subpath_down a, sub_zero, a.finish]

lemma subpath_reverse (e : (T.subdivision S).Adj x y) (t : ℝ) :
    T.subpath S x y t = T.subpath S y x (dist x.val y.val - t) := by
  rcases e with h | h <;> obtain ⟨a⟩ := h
  · rw [T.subpath_up a, T.subpath_down a, sub_sub_cancel]
  · rw [T.subpath_down a, T.subpath_up a, dist_comm]

lemma subpath_lip (e : (T.subdivision S).Adj x y) :
    LipschitzWith 1 (T.subpath S x y) := by
  rcases e with h | h <;> obtain ⟨a⟩ := h
  · rw [T.subpath_up a]
    exact a.lip
  · apply LipschitzWith.of_dist_le_mul
    intro s t
    rw [T.subpath_down a, T.subpath_down a]
    refine (a.lip.dist_le_mul _ _).trans ?_
    rw [Real.dist_eq, sub_sub_sub_cancel_left, abs_sub_comm, Real.dist_eq]

/-- A strictly interior position of a new edge is not a subdivision vertex. -/
lemma subpath_interior (e : (T.subdivision S).Adj x y) {t : ℝ}
    (ht : t ∈ Set.Ioo 0 (dist x.val y.val)) : T.subpath S x y t ∉ S := by
  rcases e with h | h <;> obtain ⟨a⟩ := h
  · rw [T.subpath_up a]
    exact a.interior ht
  · rw [T.subpath_down a]
    rw [dist_comm] at ht
    exact a.interior ⟨sub_pos.mpr ht.2, sub_lt_self _ ht.1⟩

/-- The new height increments still have slope exactly ±1. -/
lemma subpath_slope (e : (T.subdivision S).Adj x y) {t : ℝ}
    (ht : t ∈ Set.Icc 0 (dist x.val y.val)) :
    T.height (T.subpath S x y t) - T.height x.val =
      if T.height x.val < T.height y.val then t else -t := by
  rcases e with h | h <;> obtain ⟨a⟩ := h
  · rw [T.subpath_up a, ite_eq_left a.rising, a.slope ht, add_sub_cancel_left]
  · rw [dist_comm] at ht
    rw [T.subpath_down a, ite_eq_right a.rising.not_gt,
      a.slope ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩, a.tight]
    ring

/-- A subnetwork on the original space. Geodesic coverage will use that
all original vertices are among the marked points. -/
def subnetwork (S : Finset T.Point) : Network T.Point S (T.subdivision S) where
  pt x := x.val
  injective := Subtype.val_injective
  h := T.height
  len x y := dist x.val y.val
  pos _ _ e := dist_pos.mpr (fun h => e.ne (Subtype.ext h))
  tight _ _ e := by
    rcases e with h | h <;> obtain ⟨a⟩ := h
    · rw [a.tight, abs_of_pos (sub_pos.mpr a.rising)]
    · rw [dist_comm, a.tight, abs_sub_comm, abs_of_pos (sub_pos.mpr a.rising)]
  path := T.subpath S
  lip _ _ e := T.subpath_lip e
  start _ _ e := T.subpath_start e
  finish _ _ e := by rw [T.subpath_reverse e, sub_self, T.subpath_start e.symm]
  reverse _ _ e t _ := T.subpath_reverse e t
  interior _ _ e _ ht u he := T.subpath_interior e ht (he.symm ▸ u.property)
  disjoint x y u z e f up up' s hs t ht he := by
    obtain ⟨a⟩ : Nonempty (T.Gap S x y) :=
      e.resolve_right fun ⟨a⟩ => up.not_gt a.rising
    obtain ⟨b⟩ : Nonempty (T.Gap S u z) :=
      f.resolve_right fun ⟨b⟩ => up'.not_gt b.rising
    rw [T.subpath_up a, T.subpath_up b] at he
    exact a.disjoint b hs ht he
  slope _ _ e _ ht := T.subpath_slope e ht

#print axioms subpath_up
#print axioms subpath_down
#print axioms subpath_start
#print axioms subpath_reverse
#print axioms subpath_lip
#print axioms subpath_interior
#print axioms subpath_slope
#print axioms subnetwork

end GNRS.Trace.Tight
