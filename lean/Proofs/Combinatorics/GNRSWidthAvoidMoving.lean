module

public import Proofs.Combinatorics.GNRSWidthAvoidStation

/-!
# Avoiding moving marker levels

The near part of the second gap test in `sub:widthsep` of
`Papers/gnrs-article.tex`. Keep only intermediate scales and the near
anchors. At smaller scales the anchors cover their markers. At larger
scales the offset alone separates a marker from the test level.
-/

@[expose] public section

noncomputable section
open scoped Classical
namespace GNRS.Width.Avoid.Parameters
open Finset

variable {X : Type*} [Finite X] {D : X → X → ℝ} {H R : X → ℝ} {A B T : Set X}
  {π : X → X} {k m n : ℕ} {M b L c Q ε l : ℝ} {f : ℝ → X → ℝ}
  {v : ℝ → ℝ} (P : Parameters k m c Q ε) (S : Station D H R A B π k m M b)

include S in
/-- The moving test only requires expansion for markers of scale at
most `l/(10*M)` and for the anchors in `T`. -/
theorem near (hn : P.n₀ ≤ n) (hl : 0 < l) (hM : 0 < M) (hL : 0 ≤ L)
    (tiny : L ≤ 1)
    (baseline : ∀ u ∈ Set.Icc (0:ℝ) 1, ∀ p ∈ B, ∀ q ∈ B,
      |(f u p - H p) - (f u q - H q)| ≤ L * D p q)
    (sub : T ⊆ A)
    (close : ∀ u ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ T, |v u - f u y| ≤ 3*l)
    (expand : ∀ y ∈ B, π y ∈ T → R y ≤ l/(10*M) →
      Stretch c l (fun u => v u - f u y)) :
    1 - ε ≤ (grid n).E (fun u =>
      if Clear (f u) {y | y ∈ B ∧ π y ∈ T} (v u) (P.δ*l) then 1 else 0) := by
  let := Fintype.ofFinite X
  let ρ := P.δ*l/(300*M)
  let C := {y | y ∈ B ∧ π y ∈ T ∧ ρ ≤ R y ∧ R y ≤ l/(10*M)}
  have hδ := P.positive
  have hρ : 0 < ρ := by unfold ρ; positivity
  have ratio : l/(10*M) ≤ 2^P.d * ρ := by
    rw [← div_le_iff₀ hρ]
    convert P.moving using 1
    unfold ρ
    field_simp
    ring
  have size : (T ∪ C).ncard ≤ k*(1 + m*(P.d+1)) := by
    apply S.test_size (C := C) sub (fun _ h => h.1)
    intro x hx
    apply S.scale_count hx
    · intro y hy
      exact ⟨hy.1.1, hy.2, hρ.trans_le hy.1.2.2.1⟩
    intro y hy z hz
    exact hy.1.2.2.2.trans (ratio.trans
      (mul_le_mul_of_nonneg_left hz.1.2.2.1 (by positivity)))
  rw [Set.ncard_eq_toFinset_card'] at size
  refine P.avoid hn hl (T ∪ C).toFinset (size.trans (Nat.le_add_left _ _))
    (fun y u => v u - f u y) ?_ _ ?_
  · intro y hy
    rcases Set.mem_toFinset.mp hy with ht | hc
    · exact expand y (S.sub (sub ht)) (by rw [S.fixes _ (sub ht)]; exact ht)
        (by rw [S.zero _ (sub ht)]; positivity)
    · exact expand y hc.1 hc.2.1 hc.2.2.2
  rintro u hu tests y ⟨hy,ht⟩
  obtain ⟨lo,hi⟩ := S.level_offset hM hL tiny (baseline u hu) hy
  have large : P.δ*l ≤ l := mul_le_of_le_one_left hl.le P.small
  by_contra! bad
  by_cases hr : R y ≤ l/(10*M)
  · rcases le_total ρ (R y) with hm | hm
    · have h := tests y (Set.mem_toFinset.mpr (Or.inr ⟨hy,ht,hm,hr⟩))
      linarith only [h,bad,mul_pos hδ hl]
    have small : 300*M*R y ≤ P.δ*l :=
      (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 300*M)).trans_eq
        (mul_div_cancel₀ _ (by positivity))
    linarith only [bad,hi,small,abs_sub_le (v u) (f u y) (f u (π y)),
      tests _ (Set.mem_toFinset.mpr (Or.inl ht))]
  have big := (div_lt_iff₀ (by positivity : 0 < 10*M)).mp (lt_of_not_ge hr)
  rw [abs_sub_comm] at bad
  linarith only [big,lo,bad,large,hl,close u hu _ ht,abs_sub_le (f u y) (v u) (f u (π y))]

end GNRS.Width.Avoid.Parameters
