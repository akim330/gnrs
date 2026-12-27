import Proofs.Combinatorics.GNRSRealMarginal
import Proofs.Combinatorics.GNRSRecordBlocks

/-!
# Keeping the middle three quarters of available intervals

This is the shift calculation for `sub:unselected` in
`Papers/gnrs-article.tex`.
In §10 of `Research/GNRSChangingLengths.md`, discard a fixed eighth
from each end of every shifted interval, relative to its own length.
The finite ceiling law realizes the exact shorter lengths all at once.
At a demand, restriction to scales above its lower threshold leaves
the interval starts unchanged. The lattice ranks on this restricted
list bound the number of active available scales in every outcome.
-/

noncomputable section
open scoped Classical
namespace GNRS.Shifts
open Finset RecordBlocks

/-- The shortened half-open interval contains a translated integer. -/
def middle (L : Finset ℕ) (ψ : ℕ → ℝ) (θ : ℝ) (j : ℕ) : Prop :=
  ⌈start L ψ j + ψ j / 8 - θ⌉ < ⌈start L ψ j + 7 * ψ j / 8 - θ⌉

variable (L : Finset ℕ) (ψ : ℕ → ℝ) (θ : ℝ) {j : ℕ}

/-- Both endpoints of a second interval may move by an eighth of the
original width. The same translated integer witnesses both hits. -/
lemma stable {φ : ℕ → ℝ} (h : middle L ψ θ j)
    (hl : start L φ j ≤ start L ψ j + ψ j / 8)
    (hr : start L ψ j + 7 * ψ j / 8 ≤ start L φ j + φ j) :
    hit L φ θ j :=
  (Int.ceil_mono (sub_le_sub_right hl θ)).trans_lt
    (lt_of_lt_of_le h (Int.ceil_mono (sub_le_sub_right hr θ)))

lemma middle_hit (h : middle L ψ θ j) (hp : 0 ≤ ψ j) : hit L ψ θ j :=
  stable _ _ _ h (by linarith only [hp]) (by linarith only [hp])

/-- Shortening cannot create two hits in a single interval. -/
lemma middle_difference (hb : ψ j ∈ Set.Icc (0 : ℝ) 1) :
    (⌈start L ψ j + 7 * ψ j / 8 - θ⌉ : ℝ) - ⌈start L ψ j + ψ j / 8 - θ⌉ =
      if middle L ψ θ j then 1 else 0 := by
  have hlo : ⌈start L ψ j + ψ j / 8 - θ⌉ ≤ ⌈start L ψ j + 7 * ψ j / 8 - θ⌉ :=
    Int.ceil_mono (by linarith only [hb.1])
  have hhi : ⌈start L ψ j + 7 * ψ j / 8 - θ⌉ ≤ ⌈start L ψ j + ψ j / 8 - θ⌉ + 1 := by
    rw [← Int.ceil_add_one]
    exact Int.ceil_mono (by linarith only [hb.2])
  split
  · rename_i h
    unfold middle at h
    rw [hhi.antisymm (by omega), Int.cast_add, Int.cast_one, add_sub_cancel_left]
  · rename_i h
    rw [hlo.antisymm (le_of_not_gt h), sub_self]

/-- For finitely many demands use exactly the same lattice in every
test. The weights provide the length of each middle interval. -/
theorem middle_law {ι : Type*} (I : Finset ι) (p : ι → ℕ → ℝ)
    (hb : ∀ i ∈ I, ∀ j ∈ L, p i j ∈ Set.Icc (0 : ℝ) 1) :
    ∃ (S : Finset ℝ) (w : ℝ → ℝ),
      (∀ t ∈ S, 0 ≤ w t) ∧ (∑ t ∈ S, w t) = 1 ∧
      ∀ i ∈ I, ∀ j ∈ L, (∑ t ∈ S with middle L (p i) t j, w t) = 3 / 4 * p i j := by
  let T := I ×ˢ L
  let a := fun z : ι × ℕ => start L (p z.1) z.2 + p z.1 z.2 / 8
  let b := fun z : ι × ℕ => start L (p z.1) z.2 + 7 * p z.1 z.2 / 8
  obtain ⟨S, w, hw, ht, hc⟩ := ceiling_law (T.image a ∪ T.image b)
  refine ⟨S, w, fun t h => (hw t h).2, ht, ?_⟩
  intro i hi j hj
  have h : (i,j) ∈ T := mem_product.mpr ⟨hi,hj⟩
  have hl := hc _ (mem_union_left _ (mem_image_of_mem a h))
  have hr := hc _ (mem_union_right _ (mem_image_of_mem b h))
  calc
    _ = ∑ t ∈ S, (w t * (⌈b (i,j) - t⌉ : ℝ) - w t * (⌈a (i,j) - t⌉ : ℝ)) := by
      rw [sum_filter]
      refine sum_congr rfl fun t _ => ?_
      dsimp only [a,b]
      rw [← mul_sub, middle_difference _ _ _ (hb i hi j hj), mul_ite, mul_one, mul_zero]
    _ = _ := by
      rw [sum_sub_distrib, hr, hl]
      dsimp only [a,b]
      ring

/-- Removing scales of size at most the threshold leaves the upper
end of the list unchanged. -/
lemma start_filter {u : ℝ} (hu : u < scale j) :
    start (L.filter (fun i => u < scale i)) ψ j = start L ψ j := by
  unfold start
  congr 1
  ext i
  simp only [mem_filter]
  refine ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,?_⟩,h.2⟩⟩
  exact hu.trans_le (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) h.2.le)

/-- Arbitrary gaps in availability do not matter. Only the total
length between the threshold and each counted interval is used. -/
theorem available_card {u H : ℝ} (hh : 0 ≤ H)
    (hp : ∀ j ∈ L, 0 ≤ ψ j) (B : Finset ℕ)
    (hb : ∀ j ∈ B, j ∈ L ∧ u < scale j ∧
      (∑ i ∈ L with u < scale i ∧ i < j, ψ i) ≤ H ∧ middle L ψ θ j) :
    (B.card : ℝ) ≤ H + 2 := by
  let U := L.filter (fun i => u < scale i)
  have hp' : ∀ i ∈ U, 0 ≤ ψ i := fun i hi => hp i (mem_filter.mp hi).1
  have mem (j) (hj : j ∈ B) : j ∈ U :=
    mem_filter.mpr ⟨(hb j hj).1, (hb j hj).2.1⟩
  have hhit (j) (hj : j ∈ B) : hit U ψ θ j := by
    obtain ⟨hL,hu,_,hm⟩ := hb j hj
    unfold hit U
    rw [start_filter L ψ hu]
    exact middle_hit L ψ θ hm (hp j hL)
  have hinj : Set.InjOn (rank U ψ θ) B := by
    intro i hi j hj he
    rcases lt_trichotomy i j with h | h | h
    · exact ((rank_lt U ψ θ hp' (mem i hi) (mem j hj) h (hhit i hi)).ne he).elim
    · exact h
    · exact ((rank_lt U ψ θ hp' (mem j hj) (mem i hi) h (hhit j hj)).ne he.symm).elim
  have hi : B.image (rank U ψ θ) ⊆ range (⌊H + 1⌋₊ + 1) := by
    intro n hn
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hn
    have ht : tail U ψ j ≤ H := by
      unfold tail U
      rw [filter_filter]
      exact (hb j hj).2.2.1
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor
      ((rank_le U ψ θ hp' (mem j hj)).trans (by linarith only [ht]))))
  have h := card_le_card hi
  rw [card_image_of_injOn hinj, card_range] at h
  have hle : (B.card : ℝ) ≤ ⌊H + 1⌋₊ + (1 : ℝ) := by exact_mod_cast h
  linarith only [hle, Nat.floor_le (by linarith only [hh] : 0 ≤ H + 1)]

#print axioms stable
#print axioms middle_hit
#print axioms middle_difference
#print axioms middle_law
#print axioms start_filter
#print axioms available_card

end GNRS.Shifts
