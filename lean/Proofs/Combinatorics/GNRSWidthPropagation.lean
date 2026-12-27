import Proofs.Combinatorics.GNRSWidthStep

/-!
# Propagation from common bags to all ordered pairs

A positive row only needs the mandatory comparisons within each
recording bag. For the global comparison, choose a farthest active
interpolation proxy on the geodesic interval. The exit-step lemma
shows that it must be the destination.
-/

noncomputable section
open scoped Classical
namespace GNRS.Width

/-- Common-bag threshold. A field with Lipschitz constant at most
this value preserves all the required implications under a sweep. -/
def orderUnit (k : ℕ) (a : ℝ) : ℝ := a / (100 * coverBound k)

theorem orderUnit_pos (k : ℕ) {a : ℝ} (ha : 0 < a) : 0 < orderUnit k a := by
  have hm : (0 : ℝ) < coverBound k := zero_lt_one.trans_le (cover_pos k)
  unfold orderUnit
  positivity

theorem orderUnit_small (k : ℕ) {a : ℝ} (ha : a ≤ 1/4) : orderUnit k a ≤ 1 := by
  have hm : (0 : ℝ) < coverBound k := zero_lt_one.trans_le (cover_pos k)
  unfold orderUnit
  rw [div_le_iff₀ (by positivity)]
  linarith only [ha, cover_pos k]

end GNRS.Width

namespace GNRS.Width.Display
open SimpleGraph Problem Assembly Finset

universe u

variable {V : Type u} {G : SimpleGraph V} {n k : ℕ} {l : V → V → ℝ}
  {T : Decomposition G n} {a : ℝ} {h : V → ℝ} (P : Display T l h k a)

  {x y z w : V} {p q : P.X} {u u' : ℝ} {bit : P.X → Bool}

/-- The implication property for a single row. -/
def Guarded (bit : P.X → Bool) : Prop :=
  ∀ i, ∀ p ∈ P.record (T.bag i), ∀ q ∈ P.record (T.bag i),
    orderUnit k a * P.D p q ≤ P.H q - P.H p → bit p = true → bit q = true

variable [Fintype V]

/-- The rise between successive proxies pays both the rounding error
and a perturbation of Lipschitz constant `orderUnit k a`. -/
theorem mandatory (left : P.Proxy z u p) (right : P.Proxy w u' q)
    (step : P.R p ≤ 2 * distance G l z w) (lo : a * distance G l z w ≤ u' - u)
    (hi : u' - u ≤ distance G l z w) : orderUnit k a * P.D p q ≤ P.H q - P.H p := by
  have nxt := P.next_scale left right step lo hi
  have dz := P.hl.dist_nonneg P.gc z w
  have hm : (0 : ℝ) < coverBound k := zero_lt_one.trans_le (cover_pos k)
  have bound : P.D p q ≤ 15 * coverBound k * distance G l z w := by
    linarith only [P.around left.mem right.mem, mul_le_mul_of_nonneg_left step hm.le,
      mul_le_mul_of_nonneg_left nxt hm.le, mul_le_mul_of_nonneg_right (cover_pos k) dz]
  have price := mul_le_mul_of_nonneg_left bound (orderUnit_pos k P.pos).le
  have eq : orderUnit k a * (15 * coverBound k * distance G l z w) =
      15/100 * (a * distance G l z w) := by
    unfold orderUnit
    field_simp
  rw [eq] at price
  linarith only [price, lo, (abs_le.mp left.err).2, (abs_le.mp right.err).1,
    mul_le_mul_of_nonneg_left step P.pos.le, mul_le_mul_of_nonneg_left nxt P.pos.le,
    mul_nonneg P.pos.le dz]

/-- A later active proxy exists unless we are already at the destination. -/
theorem advance (guard : P.Guarded bit) (ne : x ≠ y) (rise : a * distance G l x y ≤ h y - h x)
    {f : V → P.X} (hf : ∀ v, P.Proxy v (linear (distance G l) h x y v) (f v))
    (onpath : distance G l x y = distance G l x z + distance G l z y)
    (active : bit (f z) = true) (more : z ≠ y) :
    ∃ w, distance G l x y = distance G l x w + distance G l w y ∧
      bit (f w) = true ∧ distance G l x z < distance G l x w := by
  obtain ⟨v, w, e, near, pos, step, eq⟩ :=
    P.exit_step more (P.R_nonneg _) (P.enough ne rise onpath (hf z))
  have on : distance G l x y = distance G l x w + distance G l w y := by
    linarith only [onpath, eq, P.hl.triangle P.gc x z w, P.hl.triangle P.gc x w y]
  have add : distance G l x w = distance G l x z + distance G l z w := by
    linarith only [onpath, eq, on]
  obtain ⟨lo, hi⟩ := P.increment ne rise add
  obtain ⟨i, hp, hq⟩ := P.together ((hf z).pad v near) (hf w).mem (.inr e)
  exact ⟨w, on, guard i _ hp _ hq (P.mandatory (hf z) (hf w) step lo hi) active,
    by linarith only [add, pos]⟩

/-- Mandatory comparisons on common bags imply the order threshold
on every oriented pair of true vertices. -/
theorem propagate (guard : P.Guarded bit) (rise : a * distance G l x y ≤ h y - h x)
    (active : bit (.inl x) = true) : bit (.inl y) = true := by
  by_cases ne : x = y
  · exact ne ▸ active
  obtain ⟨f, hf⟩ := P.proxies x y
  let S := {z | distance G l x y = distance G l x z + distance G l z y ∧ bit (f z) = true}
  have hx : x ∈ S := by
    refine ⟨by rw [P.hl.dist_zero P.gc, zero_add], ?_⟩
    rw [(hf x).exact_of_eq (P.linear_left x y)]
    exact active
  obtain ⟨z, ⟨onpath, act⟩, far⟩ :=
    Set.exists_max_image S (distance G l x) (Set.toFinite _) ⟨x, hx⟩
  by_cases more : z = y
  · subst z
    rwa [(hf y).exact_of_eq (P.linear_right x y)] at act
  obtain ⟨w, on, ht, gt⟩ := P.advance guard ne rise hf onpath act more
  exact (gt.not_ge (far w ⟨on, ht⟩)).elim

#print axioms orderUnit_pos
#print axioms orderUnit_small
#print axioms Guarded
#print axioms mandatory
#print axioms advance
#print axioms propagate

end GNRS.Width.Display
