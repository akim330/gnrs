import Proofs.Combinatorics.GNRSWidthPropagation

/-!
# Common brackets for every closed ball

Two markers at fixed targets above and below the center height
bracket every true bit on a ball. Their levels differ by at most
`202 M R`. The scale is at most twice the largest attained radius,
so `500 M` suffices for the variation bound.
-/

noncomputable section
open scoped Classical
namespace GNRS.Width

/-- Uniform upper constant for costs and variation. -/
def upper (k : ℕ) : ℝ := 500 * coverBound k

theorem upper_pos (k : ℕ) : 0 < upper k := by
  unfold upper
  linarith only [cover_pos k]

end GNRS.Width

namespace GNRS.Width.Display
open SimpleGraph Problem Assembly Finset

universe u

variable {V : Type u} {G : SimpleGraph V} {n k : ℕ} {l : V → V → ℝ}
  {T : Decomposition G n} {a : ℝ} {h : V → ℝ} (P : Display T l h k a)

  {x y : V} {p q : P.X} {r R : ℝ} {z : ℤ} {bit : P.X → Bool}

/-- A bracket is independent of the row that will later be sampled. -/
def Brackets (x : V) (r : ℝ) (p q : P.X) : Prop :=
  ∀ bit, P.Guarded bit → ∀ y, distance G l x y ≤ r →
    (bit p = true → bit (.inl y) = true) ∧ (bit (.inl y) = true → bit q = true)

variable [Fintype V]

theorem Guarded.incident (guard : P.Guarded bit) (hp : x ∈ P.cell p) (hq : x ∈ P.cell q)
    (rise : P.D p q ≤ P.H q - P.H p) : bit p = true → bit q = true := by
  obtain ⟨i, hi, hj⟩ := P.together hp hq (.inl rfl)
  exact guard i _ hi _ hj
    ((mul_le_of_le_one_left (P.D_nonneg _ _) (orderUnit_small k P.small)).trans rise)

/-- A common bracket for a ball at an included scale. -/
theorem at_scale (hz : z ∈ P.levels) (x : V) :
    ∃ p q, P.Brackets x ((2 : ℝ)^z) p q ∧
      P.H q - P.H p ≤ 202 * coverBound k * (2 : ℝ)^z := by
  let R := (2 : ℝ)^z
  let A := 100 * coverBound k * R
  have hr : 0 < R := by unfold R; positivity
  have hm : (0 : ℝ) < coverBound k := zero_lt_one.trans_le (cover_pos k)
  have ha : 0 ≤ A := by unfold A; positivity
  have neg : |h x - A - h x| = A := by
    rw [sub_right_comm, sub_self, zero_sub, abs_neg, abs_of_nonneg ha]
  have pos : |h x + A - h x| = A := by rw [add_sub_cancel_left, abs_of_nonneg ha]
  have hi : A ≤ 200 * coverBound k * R := by unfold A at *; linarith only [ha]
  obtain ⟨p, ep, hp⟩ := P.marker hz neg.ge (neg.le.trans hi)
  obtain ⟨q, eq, hq⟩ := P.marker hz pos.ge (pos.le.trans hi)
  have eps : a / 200 * R ≤ coverBound k * R :=
    mul_le_mul_of_nonneg_right (by linarith only [P.small, cover_pos k]) hr.le
  have el := hp.err
  have eu := hq.err
  rw [ep] at el
  rw [eq] at eu
  have low : P.H p ≤ h x - A + coverBound k * R := by
    linarith only [(abs_le.mp el).2, eps]
  have high : h x + A - coverBound k * R ≤ P.H q := by
    linarith only [(abs_le.mp eu).1, eps]
  refine ⟨p, q, ?_, ?_⟩
  · intro bit g y hy
    have yp := hp.pad y (hy.trans_eq ep.symm)
    have yq := hq.pad y (hy.trans_eq eq.symm)
    have yt : y ∈ P.cell (.inl y) := Set.mem_singleton _
    have lip : |h x - h y| ≤ coverBound k * R :=
      ((P.lip x y).trans hy).trans (le_mul_of_one_le_left hr.le (cover_pos k))
    constructor
    · apply Guarded.incident P g yp yt
      have d := P.close yp
      rw [ep] at d
      change P.D p (.inl y) ≤ h y - P.H p
      unfold A at low ha
      linarith only [d, low, (abs_le.mp lip).2, ha]
    · apply Guarded.incident P g yt yq
      have d := P.close yq
      rw [eq] at d
      rw [P.D_comm]
      change P.D q (.inl y) ≤ P.H q - h y
      unfold A at high ha
      linarith only [d, high, (abs_le.mp lip).1, ha]
  · unfold A at el eu
    linarith only [(abs_le.mp eu).2, (abs_le.mp el).1, eps]

/-- Choose the largest attained radius first. If this is zero, take
both endpoints of the bracket equal to the center. -/
theorem bracket (x : V) (hr : 0 ≤ r) :
    ∃ p q, P.Brackets x r p q ∧ P.H q - P.H p ≤ upper k * r := by
  let S := {y | distance G l x y ≤ r}
  have hx : x ∈ S := (P.hl.dist_zero P.gc x).trans_le hr
  obtain ⟨y, hy, far⟩ :=
    Set.exists_max_image S (distance G l x) (Set.toFinite _) ⟨x, hx⟩
  change distance G l x y ≤ r at hy
  by_cases pos : 0 < distance G l x y
  · obtain ⟨z, hz, lo, hi⟩ := P.include_scales.ball x y pos
    obtain ⟨p, q, brackets, span⟩ := P.at_scale hz x
    refine ⟨p, q, fun bit g v hv => brackets bit g v ((far v hv).trans lo), ?_⟩
    have mul : (0 : ℝ) ≤ coverBound k := Nat.cast_nonneg _
    unfold upper
    linarith only [span, mul_le_mul_of_nonneg_left hi mul, mul_le_mul_of_nonneg_left hy mul,
      mul_nonneg mul hr]
  · refine ⟨.inl x, .inl x, ?_, ?_⟩
    · intro bit _ v hv
      have e : x = v := P.hl.eq_of_zero P.gc
        (((far v hv).trans (le_of_not_gt pos)).antisymm (P.hl.dist_nonneg P.gc _ _))
      subst v
      exact ⟨id, id⟩
    · rw [sub_self]
      exact mul_nonneg (upper_pos _).le hr

#print axioms upper_pos
#print axioms Brackets
#print axioms Guarded.incident
#print axioms at_scale
#print axioms bracket

end GNRS.Width.Display
