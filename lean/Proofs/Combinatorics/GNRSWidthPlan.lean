import Proofs.Combinatorics.GNRSWidthTilts

/-!
# Slot selection and the prepared mean

Choose the slots, their signed allocation and the base field before
sampling the fresh noise. In each update one extra pair consists of
copies of the mean on the station and carries opposite perturbations
off it. This lets the same pair be used at empty stations.
-/

noncomputable section
open scoped Classical
namespace GNRS.Width
open Assembly Finset Relation

variable {V : Type*} [PseudoMetricSpace V] {A B : Set V} {π : V → V}
  {H R : V → ℝ} {k m r : ℕ} {M β γ : ℝ} {C : Setup k m r M β γ}
variable {T : Room H} {Z : Deck C T} {S : Station dist H R A B π k m M β}

/-- A selected block, before any fresh coefficients are drawn. -/
structure Plan (Z : Deck C T) (S : Station dist H R A B π k m M β) where
  slots : Finset C.Index
  card : slots.card = blockSize k
  mean : V → ℝ
  sum : ∀ x, (∑ i ∈ slots, Z.field i x) = slots.card * mean x
  narrow : ∀ i ∈ slots, Narrow B π dist (H + mean) (Z.level i) C.η
  tilts : Tilts T A B π k

theorem metric_laws (V : Type*) [PseudoMetricSpace V] :
    Distances (dist : V → V → ℝ) :=
  ⟨dist_self, fun _ _ => dist_nonneg, dist_comm, dist_triangle⟩

theorem block_pos (k : ℕ) : 0 < blockSize k := by unfold blockSize; positivity

/-- Preparation is possible against any admissible list of locked slots.
The resulting plan is disjoint from all of them. -/
theorem Deck.plan [Fintype V] (Z : Deck C T) (S : Station dist H R A B π k m M β)
    (locked : Finset C.Index) (size : locked.card ≤ r) :
    ∃ P : Plan Z S, Disjoint P.slots locked := by
  let free := univ \ locked
  have many : recordCount k m C.n * (blockSize k - 1) < free.card := by
    have count := C.enough
    unfold free
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    omega
  obtain ⟨s, sub, card, control⟩ :=
    select S C.resolve (metric_laws V) free (fun i _ => Z.level_field B i) many
  have pos : 0 < (s.card : ℝ) := by rw [card]; exact_mod_cast block_pos k
  let f := fun x => (∑ i ∈ s, Z.field i x) / s.card
  have sum (x) : (∑ i ∈ s, Z.field i x) = s.card * f x :=
    (mul_div_cancel₀ _ pos.ne').symm
  have mean (x) (_ : x ∈ B) : (∑ i ∈ s, Z.level i x) = s.card * (H + f) x := by
    simp only [Deck.level, sum_add_distrib, sum, sum_const, nsmul_eq_mul, Pi.add_apply, mul_add]
  obtain ⟨tilts⟩ := S.tilts T
  refine ⟨⟨s, card, f, sum, narrow_of_selected control mean, tilts⟩, ?_⟩
  exact disjoint_left.mpr fun _ hs hl => (mem_sdiff.mp (sub hs)).2 hl

namespace Plan
variable (P : Plan Z S)

/-- Full unperturbed height plus the selected mean field. -/
def base : V → ℝ := H + P.mean

theorem lipschitz (x y : V) : |P.mean x - P.mean y| ≤ C.ℓ * dist x y := by
  have pos : 0 < (P.slots.card : ℝ) := by rw [P.card]; exact_mod_cast block_pos k
  apply le_of_mul_le_mul_left _ pos
  rw [← abs_of_pos pos, ← abs_mul, abs_of_pos pos, mul_sub, ← P.sum, ← P.sum,
    ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans (sum_le_sum (fun i (_ : i ∈ P.slots) => Z.bounds.2.2 i x y))
  rw [sum_const, nsmul_eq_mul]

theorem field : Field B dist H P.base C.ℓ := by
  intro x _ y _
  simp only [base, Pi.add_apply, add_sub_cancel_left]
  exact P.lipschitz _ _

theorem prepared : Prepared dist H P.base C.a := by
  intro x y
  simp only [base, Pi.add_apply, add_sub_cancel_left]
  exact (P.lipschitz _ _).trans (mul_le_mul_of_nonneg_right
    (by linarith only [C.slack]) dist_nonneg)

/-- Allocate one signed pair to the noise and one per possible anchor. -/
def order : (Fin (k+1) ⊕ Fin (k+1)) ≃ P.slots :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe, P.card, blockSize, two_mul])

/-- Slot whose threshold is tested after launch. -/
def plus : C.Index := (P.order (.inl 0)).val

/-- Its partner carries the opposite perturbation. -/
def minus : C.Index := (P.order (.inr 0)).val

theorem plus_mem : P.plus ∈ P.slots := (P.order (.inl 0)).property
theorem minus_mem : P.minus ∈ P.slots := (P.order (.inr 0)).property
theorem distinct : P.plus ≠ P.minus := by
  intro e
  have bad : (Sum.inl (0 : Fin (k+1)) : Fin (k+1) ⊕ Fin (k+1)) = .inr 0 :=
    P.order.injective (Subtype.ext e)
  cases bad

#print axioms Plan
#print axioms metric_laws
#print axioms block_pos
#print axioms Deck.plan
#print axioms lipschitz
#print axioms field
#print axioms prepared
#print axioms order
#print axioms plus_mem
#print axioms minus_mem
#print axioms distinct

end Plan
end GNRS.Width
