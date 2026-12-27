import Proofs.Combinatorics.GNRSCellBands
import Proofs.Combinatorics.GNRSChopGraph

/-!
# A common finite family of padded refinements

At every band radius use the partition theorem for the actual graph
with its new edge lengths. One Boolean word suffices for all the radii
together, as only a single radius has to succeed at any one demand.
The parity costs one more bit. This gives the probability bound in §9
of `Research/GNRSChangingLengths.md` with no product over the list of
nonempty bands.
-/

noncomputable section
open scoped Classical
namespace GNRS.Cells
open Chop Finset SimpleGraph

/-- The parity and the word used for all the further partitions. -/
abbrev Trial (k : ℕ) := Bool × Word k

theorem trial_total (k) : ∑ _ : Trial k, prob k / 2 = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [← sum_div, prob_total, Fintype.sum_bool]
  norm_num

variable {X ι : Type*} [Fintype X] {k : ℕ}

namespace Family
variable [MetricSpace X] (P : Family X ι)

/-- Allow the finite scale list to depend on the first family. -/
def levels : Finset ℤ := univ.image P.index

/-- A label stores the exponent, the old part and the new part. -/
abbrev Label := P.levels × ι × X

/-- The geometry of the second partition. Only nonempty cells need
the comparison with the original diameter bound. -/
structure Refinement (k : ℕ) where
  F : Trial k → Family X P.Label
  sub : ∀ t p, (F t).cell p ⊆ P.cell p.2.1
  cap : ∀ t p x, x ∈ (F t).cell p → (F t).size p ≤ P.size p.2.1
  diam : ∀ t p x, x ∈ (F t).cell p → ∀ y, y ∈ (F t).cell p →
    dist x y ≤ (F t).size p
  success : ∀ i x y, x ∈ P.cell i → 0 < P.weight x →
    100000 * dist x y ≤ alpha k * P.weight x →
    ∃ t, ∃ p : P.Label, p.2.1 = i ∧ x ∈ (F t).cell p ∧ y ∈ (F t).cell p ∧
      alpha k / 2 * (F t).size p ≤ (F t).weight x ∧
      alpha k / 2 * (F t).size p ≤ (F t).weight y

/-- Use each partition draw simultaneously at all band scales. -/
theorem refine_of_partitions
    (h : ∀ j : ℤ, ∃ L : Word k → X → X,
      (∀ c x y, L c x = L c y → dist x y ≤ Cells.size j) ∧
      ∀ x, ∃ c, ∀ y, dist x y ≤ alpha k * Cells.size j → L c y = L c x) :
    Nonempty (P.Refinement k) := by
  choose L hd hp using h
  let label (c : Word k) (j : ℤ) := L j c
  let F (t : Trial k) := P.bands P.levels t.1 (label t.2)
  refine ⟨⟨F, fun t p => P.band_in _ _ _ p,
    fun t p x hx => P.band_size _ _ _ hx,
    fun t p x hx y hy => P.band_diam _ _ _ (fun j => hd j t.2) _ hx hy, ?_⟩⟩
  intro i x y hx hw hxy
  obtain ⟨c, hc⟩ := hp (P.index x) x
  let t := (parity (P.index x), c)
  have hj : P.index x ∈ P.levels := mem_image_of_mem _ (mem_univ x)
  let p : P.Label := (⟨P.index x, hj⟩, i, label c (P.index x) x)
  have ha : alpha k ≤ 1 := (alpha_le k).trans (by norm_num)
  refine ⟨t, p, rfl, (F t).pair_pad (alpha_pos k) ha ?_ ?_⟩
  · exact P.fits_pair hw (alpha_pos k) hxy
  · exact P.band_cover _ t.1 (label c) hx hw hj rfl ha hc

end Family

/-- Specialize to the metric with the changed lengths. -/
theorem refinement {G : SimpleGraph X} {m : X → X → ℝ}
    (gc : G.Connected) (hm : Problem.Lengths G m)
    (ex : ¬ Problem.Minor (⊤ : SimpleGraph (Fin k)) G) (P : Family X ι) :
    letI := hm.metric gc
    Nonempty (P.Refinement k) := by
  let _ := hm.metric gc
  exact P.refine_of_partitions fun j => hm.partition gc ex (size_pos j)

#print axioms trial_total
#print axioms Family.refine_of_partitions
#print axioms refinement

end GNRS.Cells
