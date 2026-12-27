import Proofs.Combinatorics.GNRSWidthRanks

/-!
# Simultaneous slot selection at an enlarged station

For a strict reversal, apply the two comparisons with the shifted
thresholds to the two slots witnessing it. Their common record
then puts every selected slot within the prescribed tolerance.
The mean has the same tolerance as the slots, supplying both
conditions of `Narrow` in the station comparison.
-/

noncomputable section
open scoped Classical
namespace GNRS.Width
open Assembly Finset

variable {V : Type*} {A B : Set V} {π : V → V} {D : V → V → ℝ}
  {H R U W : V → ℝ} {p q v w : V} {k m n : ℕ}
  {M β φ ℓ η : ℝ}

variable [Fintype V] {Z : V → ℝ}

namespace Book

theorem control (E : Book B π D H ℓ η m n)
    (S : Station D H R A B π k m M β) (P : Resolution M β φ ℓ η n) (d : Distances D)
    (hu : Field B D H U ℓ) (hw : Field B D H W ℓ) (hz : Field B D H Z ℓ)
    (sameU : E.code A U = E.code A Z) (sameW : E.code A W = E.code A Z)
    (hp : p ∈ B) (hq : q ∈ B) (up : U q < U p) (down : W p < W q) :
    |Z p - Z q| ≤ η * D (π p) (π q) := by
  obtain ⟨dist, gap⟩ := S.reversal P d hu hw hp hq up down
  have ne : p ≠ q := by rintro rfl; exact (lt_irrefl _ up)
  obtain ⟨r, hr, x, hx, closeP⟩ :=
    (E (π p) (π q)).approx _ hp _ hq rfl rfl ne dist gap
  have dist' : 0 < D (π q) (π p) := by rw [d.comm]; exact dist
  have gap' : |H q - H p| ≤ 3 * ℓ * D (π q) (π p) := by
    rw [abs_sub_comm, d.comm]
    exact gap
  obtain ⟨s, hs, y, hy, closeQ⟩ :=
    (E (π q) (π p)).approx _ hq _ hp rfl rfl ne.symm dist' gap'
  rw [d.comm (π q) (π p)] at closeQ
  have pair : (x,y) ∈ (E (π p) (π q)).points.toFinset ×ˢ (E (π q) (π p)).points.toFinset :=
    mem_product.mpr ⟨Set.mem_toFinset.mpr hx, Set.mem_toFinset.mpr hy⟩
  have lo : H y - H x - η * D (π p) (π q) / 3 ∈ E.cuts (π p) (π q) :=
    mem_union_left _ (mem_image_of_mem _ pair)
  have hi : H y - H x + η * D (π p) (π q) / 3 ∈ E.cuts (π p) (π q) :=
    mem_union_right _ (mem_image_of_mem _ pair)
  have lower := (E.same sameU (S.anchor _ hp) (S.anchor _ hq) hr hs lo).mp
  have upper := mt (E.same sameW (S.anchor _ hp) (S.anchor _ hq) hr hs hi).mpr
  have pos := mul_pos P.tol dist
  rw [abs_le]
  constructor
  · have l := lower (by linarith only [up, pos, (abs_le.mp (closeP _ hu)).2,
      (abs_le.mp (closeQ _ hu)).1])
    linarith only [l, pos, (abs_le.mp (closeP _ hz)).1, (abs_le.mp (closeQ _ hz)).2]
  · have h := le_of_not_gt (upper (by
      linarith only [down, pos, (abs_le.mp (closeP _ hw)).1, (abs_le.mp (closeQ _ hw)).2]))
    linarith only [h, pos, (abs_le.mp (closeP _ hz)).2, (abs_le.mp (closeQ _ hz)).1]

end Book

variable {I : Type} {s : Finset I} {u : I → V → ℝ}

/-- Simultaneous selection, before choosing any fresh noise. -/
theorem select (S : Station D H R A B π k m M β)
    (P : Resolution M β φ ℓ η n) (d : Distances D)
    (free : Finset I) (field : ∀ i ∈ free, Field B D H (u i) ℓ)
    {r : ℕ} (many : recordCount k m n * (r - 1) < free.card) :
    ∃ s ⊆ free, s.card = r ∧
      ∀ i ∈ s, ∀ j ∈ s, ∀ t ∈ s, ∀ p ∈ B, ∀ q ∈ B,
        u i q < u i p → u j p < u j q → |u t p - u t q| ≤ η * D (π p) (π q) := by
  obtain ⟨E⟩ := S.book P
  let tag := fun i => E.code A (u i)
  have bound := Nat.mul_le_mul_right (r - 1) (E.code_count S.size)
  obtain ⟨b, _, lots⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := free) (t := univ) (f := tag) (fun _ _ => mem_univ _)
    (by rw [card_univ]; exact bound.trans_lt many)
  have enough : r ≤ (free.filter (fun i => tag i = b)).card := by omega
  obtain ⟨s, sub, count⟩ := exists_subset_card_eq enough
  have free' : s ⊆ free := sub.trans (filter_subset _ _)
  have same (i) (hi : i ∈ s) : E.code A (u i) = b := (mem_filter.mp (sub hi)).2
  refine ⟨s, free', count, ?_⟩
  intro i hi j hj t ht p hp q hq
  exact E.control S P d (field _ (free' hi)) (field _ (free' hj)) (field _ (free' ht))
    ((same i hi).trans (same t ht).symm) ((same j hj).trans (same t ht).symm) hp hq

omit [Fintype V] in
/-- Inverting the mean forces another selected slot to reverse
strictly. The absolute comparison then bounds both the old and
the mean gap. -/
theorem narrow_of_selected {f : V → ℝ}
    (control : ∀ i ∈ s, ∀ j ∈ s, ∀ t ∈ s, ∀ p ∈ B, ∀ q ∈ B,
      u i q < u i p → u j p < u j q → |u t p - u t q| ≤ η * D (π p) (π q))
    (mean : ∀ p ∈ B, (∑ i ∈ s, u i p) = s.card * f p) :
    ∀ i ∈ s, Narrow B π D f (u i) η := by
  intro i hi p hp q hq le up
  have pos : 0 < (s.card : ℝ) := by exact_mod_cast card_pos.mpr ⟨i, hi⟩
  have rev : ∃ j ∈ s, u j p < u j q := by
    by_contra! bad
    have lt := sum_lt_sum bad ⟨i, hi, up⟩
    rw [mean _ hq, mean _ hp] at lt
    exact lt.not_ge (mul_le_mul_of_nonneg_left le pos.le)
  obtain ⟨j, hj, down⟩ := rev
  have bound (t) (ht : t ∈ s) := control i hi j hj t ht p hp q hq up down
  refine ⟨(abs_le.mp (bound i hi)).2, ?_⟩
  have total := sum_le_sum (s := s) (fun t ht =>
    (show u t q - u t p ≤ η * D (π p) (π q) by linarith only [(abs_le.mp (bound t ht)).1]))
  rw [sum_sub_distrib, mean q hq, mean p hp, sum_const, nsmul_eq_mul, ← mul_sub] at total
  exact le_of_mul_le_mul_left total pos

#print axioms Book.control
#print axioms select
#print axioms narrow_of_selected

end GNRS.Width
