import Proofs.Combinatorics.GNRSWidthAvoidCount
import Proofs.Combinatorics.GNRSWidthAvoidParameters

/-!
# Avoiding fixed levels of an arbitrarily large station

Lemma `lem:avoid` of `Papers/gnrs-article.tex`. A single enlarged interval
about each anchor covers all of its sufficiently small markers. Among the
remaining markers retain only those which could possibly fail. Their
displayed levels are confined to a controlled interval, so the estimate
`Station.interval_count` applies without reference to the number of scales.
-/

noncomputable section
open scoped Classical
namespace GNRS.Width
open Finset Avoid

variable {X : Type*} [Finite X] {D : X → X → ℝ} {H R : X → ℝ} {A B C T : Set X}
  {π : X → X} {k m n d : ℕ} {M b L c Q ε l : ℝ} {h0 : X → ℝ}
  {v : ℝ → ℝ} (S : Station D H R A B π k m M b)

include S in
/-- Count a set of active markers by its fibers, adding at most one
test per anchor. The anchor subset may be restricted in a near test. -/
theorem Station.test_size (anchors : T ⊆ A) (sub : C ⊆ B)
    (per : ∀ x ∈ A, {y | y ∈ C ∧ π y = x}.ncard ≤ m*(d+1)) :
    (T ∪ C).ncard ≤ k*(1 + m*(d+1)) := by
  let := Fintype.ofFinite X
  let fiber (x : X) := {y | y ∈ C ∧ π y = x}
  have cover : C.toFinset ⊆ A.toFinset.biUnion (fun x => (fiber x).toFinset) := by
    intro y hy
    have h := Set.mem_toFinset.mp hy
    exact mem_biUnion.mpr ⟨π y, Set.mem_toFinset.mpr (S.anchor _ (sub h)),
      Set.mem_toFinset.mpr ⟨h, rfl⟩⟩
  have count : C.ncard ≤ A.ncard * (m*(d+1)) := by
    rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card']
    apply (card_le_card cover).trans
    apply card_biUnion_le_card_mul
    intro x hx
    rw [← Set.ncard_eq_toFinset_card']
    exact per x (Set.mem_toFinset.mp hx)
  refine (Set.ncard_union_le _ _).trans ?_
  rw [mul_add, mul_one]
  exact Nat.add_le_add ((Set.ncard_le_ncard anchors).trans S.size)
    (count.trans (Nat.mul_le_mul_right _ S.size))

/-- A scalar test avoids all recorded levels by the indicated margin. -/
def Clear (f : X → ℝ) (B : Set X) (v g : ℝ) : Prop := ∀ y ∈ B, g ≤ |v - f y|

/-- A scalar test also avoids one extra level, for the two-column case. -/
def Clears (f : X → ℝ) (B : Set X) (extra v g : ℝ) : Prop :=
  g ≤ |v - extra| ∧ Clear f B v g

namespace Avoid.Parameters
variable (P : Parameters k m c Q ε)

include S in
/-- Avoid all recorded levels, together with one additional scalar.
Taking that scalar arbitrarily handles the version without an extra level. -/
theorem station (hn : P.n₀ ≤ n) (hl : 0 < l) (hM : 0 < M) (hL : 0 ≤ L)
    (tiny : L ≤ 1)
    (baseline : ∀ p ∈ B, ∀ q ∈ B, |(h0 p - H p) - (h0 q - H q)| ≤ L * D p q)
    (expand : Stretch c l v)
    (diam : ∀ u ∈ Set.Icc (0:ℝ) 1, ∀ t ∈ Set.Icc (0:ℝ) 1, |v u - v t| ≤ Q*l)
    (extra : ℝ) :
    1 - ε ≤ (grid n).E (fun u => if Clears h0 B extra (v u) (P.δ*l)
      then 1 else 0) := by
  let := Fintype.ofFinite X
  let ρ := P.δ*l/(300*M)
  let C := {y | y ∈ B ∧ ρ ≤ R y ∧ ∃ u ∈ Set.Icc (0:ℝ) 1, |v u - h0 y| < P.δ*l}
  have hδ := P.positive
  have hρ : 0 < ρ := by unfold ρ; positivity
  have ratio : 6 + (Q+2)*l / (50*M*ρ) ≤ 2^P.d := by
    convert P.fixed using 1
    unfold ρ
    field_simp
    ring
  have width : ∀ y ∈ C, ∀ z ∈ C, |h0 y - h0 z| ≤ (Q+2)*l := by
    rintro y ⟨-, -, u, hu, hy⟩ z ⟨-, -, t, ht, hz⟩
    rw [abs_sub_comm] at hy
    linarith only [abs_sub_le (h0 y) (v u) (h0 z), abs_sub_le (v u) (v t) (h0 z),
      diam u hu t ht, hy, hz, mul_le_mul_of_nonneg_right P.small hl.le]
  have size : (A ∪ C).ncard ≤ k*(1 + m*(P.d+1)) := by
    apply S.test_size (C := C) (Set.Subset.refl _) (fun _ h => h.1)
    intro x hx
    exact S.interval_count hM hL tiny baseline hx hρ
      (fun _ h => ⟨h.1.1, h.2, h.1.2.1⟩)
      (fun y hy z hz => width y hy.1 z hz.1) ratio
  let s := insert extra ((A ∪ C).toFinset.image h0)
  have budget : s.card ≤ 1 + k*(1 + m*(P.d+1)) := by
    rw [add_comm]
    rw [Set.ncard_eq_toFinset_card'] at size
    exact (card_insert_le _ _).trans (Nat.add_le_add_right (card_image_le.trans size) _)
  refine P.avoid hn hl s budget (fun a u => v u - a) ?_ _ ?_
  · intro a _ u hu t ht
    rw [sub_sub_sub_cancel_right]
    exact expand u hu t ht
  intro u hu tests
  have enlarged : P.δ*l ≤ 2*P.δ*l := by linarith only [mul_pos hδ hl]
  have safe (y : X) (hy : y ∈ A ∪ C) : 2*P.δ*l ≤ |v u - h0 y| :=
    tests _ (mem_insert_of_mem (mem_image_of_mem _ (Set.mem_toFinset.mpr hy)))
  refine ⟨enlarged.trans (tests _ (mem_insert_self _ _)), ?_⟩
  intro y hy
  by_contra! bad
  rcases le_total ρ (R y) with hr | hr
  · exact bad.not_ge (enlarged.trans (safe _ (Or.inr ⟨hy,hr,u,hu,bad⟩)))
  have offset := (S.level_offset hM hL tiny baseline hy).2
  have small : 300*M*R y ≤ P.δ*l :=
    (mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ 300*M)).trans_eq
      (mul_div_cancel₀ _ (by positivity))
  linarith only [bad, offset, small, abs_sub_le (v u) (h0 y) (h0 (π y)),
    safe _ (Or.inl (S.anchor _ hy))]

end Avoid.Parameters

#print axioms Station.test_size
#print axioms Avoid.Parameters.station

end GNRS.Width
