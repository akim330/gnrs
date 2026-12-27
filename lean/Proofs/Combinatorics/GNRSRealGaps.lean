import Proofs.Combinatorics.GNRSRealNetwork

/-!
# The consecutive marked points of a geometric graph

Mark a finite set `S` of points. A new edge is exactly a nonempty interval
on an original edge with both endpoints in `S` and no mark strictly
between them. Its uphill orientation is inherited from the old edge.

Two marked points determine at most one such interval: the lower end
identifies the lower vertex of the original edge, and likewise for the
upper end. Intersecting open intervals must have the same endpoints,
since an endpoint strictly inside another gap would be a forbidden mark.
-/

noncomputable section
namespace GNRS.Trace.Tight
open SimpleGraph

variable {V : Type*} {G : SimpleGraph V} (T : Tight G)

/-- An uphill interval between consecutive marks. Coordinates `lo` and
`hi` are measured from the lower endpoint `v` of the original edge. -/
structure Gap (S : Finset T.Point) (x y : S) where
  v : V
  w : V
  e : G.Adj v w
  up : T.h v < T.h w
  lo : ℝ
  hi : ℝ
  left : 0 ≤ lo
  strict : lo < hi
  right : hi ≤ T.len v w
  src : T.edge e up lo = x.val
  dst : T.edge e up hi = y.val
  free : ∀ s ∈ Set.Ioo lo hi, T.edge e up s ∉ S

/-- On a chart excluding its top, recover the old lower endpoint. -/
def lower : T.Point → V
  | .vertex v => v
  | .inside v _ _ _ _ _ => v

/-- On a chart excluding its bottom, recover the old upper endpoint. -/
def upper : T.Point → V
  | .vertex w => w
  | .inside _ w _ _ _ _ => w

namespace Gap
variable {T} {S : Finset T.Point} {x y u z : S} (a : T.Gap S x y)

lemma lower_src : T.lower x.val = a.v := by
  rw [← a.src]
  rcases a.left.eq_or_lt with h | h
  · rw [T.edge_left a.e a.up h.ge]
    rfl
  · rw [T.edge_inside a.e a.up ⟨h, a.strict.trans_le a.right⟩]
    rfl

lemma upper_dst : T.upper y.val = a.w := by
  rw [← a.dst]
  rcases a.right.eq_or_lt with h | h
  · rw [T.edge_right a.e a.up h.ge]
    rfl
  · rw [T.edge_inside a.e a.up ⟨a.left.trans_lt a.strict, h⟩]
    rfl

lemma height_src : T.height x.val = T.h a.v + a.lo := by
  rw [← a.src, T.edge_height a.e a.up ⟨a.left, a.strict.le.trans a.right⟩]

lemma height_dst : T.height y.val = T.h a.v + a.hi := by
  rw [← a.dst, T.edge_height a.e a.up ⟨a.left.trans a.strict.le, a.right⟩]

/-- The ordered endpoints determine the old chart and then its coordinates. -/
instance unique : Subsingleton (T.Gap S x y) where
  allEq a b := by
    have hv := a.lower_src.symm.trans b.lower_src
    have hw := a.upper_dst.symm.trans b.upper_dst
    have hlo := a.height_src.symm.trans b.height_src
    have hhi := a.height_dst.symm.trans b.height_dst
    rw [hv] at hlo hhi
    have h₁ := add_left_cancel hlo
    have h₂ := add_left_cancel hhi
    cases a
    cases b
    simp only at hv hw h₁ h₂
    subst_vars
    rfl

include a in
lemma rising : T.height x.val < T.height y.val := by
  rw [a.height_src, a.height_dst]
  exact add_lt_add_right a.strict _

variable [Fintype V]

lemma length_eq : dist x.val y.val = a.hi - a.lo := by
  rw [← a.src, ← a.dst, T.edge_dist a.e a.up ⟨a.left, a.strict.le.trans a.right⟩
    ⟨a.left.trans a.strict.le, a.right⟩, abs_sub_comm, abs_of_pos (sub_pos.mpr a.strict)]

include a in
lemma tight : dist x.val y.val = T.height y.val - T.height x.val := by
  rw [a.length_eq, a.height_src, a.height_dst, add_sub_add_left_eq_sub]

/-- The new chart is a translated old chart with constant continuation
off its own shorter interval. -/
def run (t : ℝ) : T.Point :=
  T.edge a.e a.up (a.lo + Set.projIcc 0 (dist x.val y.val) dist_nonneg t)

lemma run_eq {t : ℝ} (ht : t ∈ Set.Icc 0 (dist x.val y.val)) :
    a.run t = T.edge a.e a.up (a.lo + t) := by
  rw [run, Set.projIcc_of_mem _ ht]

lemma start : a.run 0 = x.val := by
  rw [a.run_eq ⟨le_rfl, dist_nonneg⟩, add_zero, a.src]

lemma finish : a.run (dist x.val y.val) = y.val := by
  rw [a.run_eq ⟨dist_nonneg, le_rfl⟩, a.length_eq, add_sub_cancel, a.dst]

lemma lip : LipschitzWith 1 a.run := by
  apply LipschitzWith.of_dist_le_mul
  intro s t
  unfold run
  refine ((T.edge_lip a.e a.up).dist_le_mul _ _).trans ?_
  rw [Real.dist_eq, add_sub_add_left_eq_sub, NNReal.coe_one, one_mul]
  have h := (LipschitzWith.projIcc (dist_nonneg (x := x.val) (y := y.val))).dist_le_mul s t
  exact h

lemma slope {t : ℝ} (ht : t ∈ Set.Icc 0 (dist x.val y.val)) :
    T.height (a.run t) = T.height x.val + t := by
  rw [a.run_eq ht, T.edge_height a.e a.up, a.height_src, add_assoc]
  rw [a.length_eq] at ht
  exact ⟨add_nonneg a.left ht.1, ((add_le_add_right ht.2 _).trans_eq (add_sub_cancel _ _)).trans a.right⟩

lemma inside {t : ℝ} (ht : t ∈ Set.Ioo 0 (dist x.val y.val)) :
    a.lo + t ∈ Set.Ioo a.lo a.hi := by
  rw [a.length_eq] at ht
  exact ⟨lt_add_of_pos_right _ ht.1, (add_lt_add_right ht.2 _).trans_eq (add_sub_cancel _ _)⟩

lemma interior {t : ℝ} (ht : t ∈ Set.Ioo 0 (dist x.val y.val)) :
    a.run t ∉ S := by
  rw [a.run_eq ⟨ht.1.le, ht.2.le⟩]
  exact a.free _ (a.inside ht)

omit [Fintype V] in
/-- Two gaps on the same old edge sharing an interior point have the
same endpoints. Otherwise one of the marked endpoints falls strictly
inside the other gap. -/
private lemma common {v w : V} (e : G.Adj v w) (up : T.h v < T.h w)
    {l r l' r' t : ℝ} (ht : t ∈ Set.Ioo l r) (ht' : t ∈ Set.Ioo l' r')
    (a₁ : T.edge e up l ∈ S) (a₂ : T.edge e up r ∈ S)
    (b₁ : T.edge e up l' ∈ S) (b₂ : T.edge e up r' ∈ S)
    (ha : ∀ s ∈ Set.Ioo l r, T.edge e up s ∉ S)
    (hb : ∀ s ∈ Set.Ioo l' r', T.edge e up s ∉ S) : l = l' ∧ r = r' := by
  constructor
  · exact le_antisymm (le_of_not_gt fun h => hb l ⟨h, ht.1.trans ht'.2⟩ a₁)
      (le_of_not_gt fun h => ha l' ⟨h, ht'.1.trans ht.2⟩ b₁)
  · exact le_antisymm (le_of_not_gt fun h => ha r' ⟨ht.1.trans ht'.2, h⟩ b₂)
      (le_of_not_gt fun h => hb r ⟨ht'.1.trans ht.2, h⟩ a₂)

/-- Disjointness of the original open edges first identifies the chart;
then the consecutive-mark condition determines both new endpoints. -/
lemma disjoint (b : T.Gap S u z) {s t : ℝ} (hs : s ∈ Set.Ioo 0 (dist x.val y.val))
    (ht : t ∈ Set.Ioo 0 (dist u.val z.val)) (he : a.run s = b.run t) :
    x = u ∧ y = z ∧ s = t := by
  have hs' := a.inside hs
  have ht' := b.inside ht
  rw [a.run_eq ⟨hs.1.le, hs.2.le⟩, b.run_eq ⟨ht.1.le, ht.2.le⟩,
    T.edge_inside a.e a.up ⟨a.left.trans_lt hs'.1, hs'.2.trans_le a.right⟩,
    T.edge_inside b.e b.up ⟨b.left.trans_lt ht'.1, ht'.2.trans_le b.right⟩] at he
  obtain ⟨hv, hw, hst⟩ := Point.inside.inj he
  cases a with
  | mk v w e up l r _ _ _ h₁ h₂ ha =>
    cases b with
    | mk v' w' e' up' l' r' _ _ _ k₁ k₂ hb =>
      simp only at hv hw hst hs' ht'
      subst v' w'
      rw [← hst] at ht'
      obtain ⟨rfl, rfl⟩ := common e up hs' ht' (h₁.symm ▸ x.property) (h₂.symm ▸ y.property)
        (k₁.symm ▸ u.property) (k₂.symm ▸ z.property) ha hb
      exact ⟨Subtype.ext (h₁.symm.trans k₁), Subtype.ext (h₂.symm.trans k₂), add_left_cancel hst⟩

end Gap

/-- Subdivide each edge at the finitely many marks, taking both directions
of the adjacency relation. The vertex type is the mesh itself. -/
def subdivision (S : Finset T.Point) : SimpleGraph S where
  Adj x y := Nonempty (T.Gap S x y) ∨ Nonempty (T.Gap S y x)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by
    rcases h with h | h <;> obtain ⟨a⟩ := h <;> exact lt_irrefl _ a.rising⟩

#print axioms Gap.lower_src
#print axioms Gap.upper_dst
#print axioms Gap.height_src
#print axioms Gap.height_dst
#print axioms Gap.unique
#print axioms Gap.rising
#print axioms Gap.length_eq
#print axioms Gap.tight
#print axioms Gap.run_eq
#print axioms Gap.start
#print axioms Gap.finish
#print axioms Gap.lip
#print axioms Gap.slope
#print axioms Gap.inside
#print axioms Gap.interior
#print axioms Gap.disjoint
#print axioms subdivision

end GNRS.Trace.Tight
