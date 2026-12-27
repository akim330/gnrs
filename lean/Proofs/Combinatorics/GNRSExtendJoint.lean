import Proofs.Combinatorics.GNRSMarkedDrop
import Proofs.Combinatorics.GNRSCellWeight

/-!
# Jointly sampling one bit at every vertex of every disjoint cell

For `lem:loc` in §10 of `Papers/gnrs-article.tex` the marked
experiments are defined separately in each cell. Take a finite
product, preserving both directed drops and therefore all within-cell
disagreements. Vertices outside the cells can take arbitrary bits.
-/

noncomputable section
open scoped Classical
namespace GNRS.Extend
open Finset Assembly Cells

variable {V ι : Type*} (T : Set V) (L M : Law V)

/-- Use the first sample on `T`, and the second on its complement. -/
def joint : Law V where
  Ω := L.Ω × M.Ω
  finite := inferInstance
  w p := L.w p.1 * M.w p.2
  pos _ := mul_nonneg (L.pos _) (M.pos _)
  bit p x := if x ∈ T then L.bit p.1 x else M.bit p.2 x

lemma joint_mass (hl : L.mass = 1) (hm : M.mass = 1) :
    (joint T L M).mass = 1 := by
  change (∑ p : L.Ω × M.Ω, L.w p.1 * M.w p.2) = 1
  rw [Fintype.sum_prod_type]
  unfold Law.mass at hl hm
  simp only [← mul_sum, hm, mul_one, hl]

lemma joint_left (hm : M.mass = 1) {x y : V} (hx : x ∈ T) (hy : y ∈ T) :
    (joint T L M).dropMass x y = L.dropMass x y := by
  simp only [Law.dropMass, joint, ite_eq_left hx, ite_eq_left hy]
  erw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  unfold Law.mass at hm
  by_cases h : L.bit i x = true ∧ L.bit i y = false <;>
    simp only [h, true_and, ite_true, ite_false, ← mul_sum, hm, mul_one, sum_const_zero]

lemma joint_right (hl : L.mass = 1) {x y : V} (hx : x ∉ T) (hy : y ∉ T) :
    (joint T L M).dropMass x y = M.dropMass x y := by
  simp only [Law.dropMass, joint, ite_eq_right hx, ite_eq_right hy]
  erw [Fintype.sum_prod_type_right]
  apply sum_congr rfl
  intro i _
  unfold Law.mass at hl
  by_cases h : M.bit i x = true ∧ M.bit i y = false <;>
    simp only [h, true_and, ite_true, ite_false, ← sum_mul, hl, one_mul, sum_const_zero]

/-- Induction over the finite set of cells avoids any universe
restriction on their indices. -/
theorem joint_on (P : Family V ι) (A : ι → Law V) (ha : ∀ i, (A i).mass = 1)
    (s : Finset ι) :
    ∃ M : Law V, M.mass = 1 ∧
      ∀ i ∈ s, ∀ x ∈ P.cell i, ∀ y ∈ P.cell i, M.dropMass x y = (A i).dropMass x y := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨Law.blank 1 zero_le_one, ?_, ?_⟩
    · exact Law.blank_mass _ _
    · simp
  | @insert i s hi ih =>
    obtain ⟨M, hm, hd⟩ := ih
    refine ⟨joint (P.cell i) (A i) M, joint_mass _ _ _ (ha i) hm, ?_⟩
    intro j hj x hx y hy
    rcases mem_insert.mp hj with rfl | hj
    · exact joint_left _ _ _ hm hx hy
    · have hne := ne_of_mem_of_not_mem hj hi
      have hx' : x ∉ P.cell i := fun h => hne (P.unq _ _ _ hx h)
      have hy' : y ∉ P.cell i := fun h => hne (P.unq _ _ _ hy h)
      exact (joint_right _ _ _ (ha i) hx' hy').trans (hd j hj x hx y hy)

/-- Both statistics are now simultaneously available on every cell. -/
theorem joint_all [Fintype ι] (P : Family V ι) (A : ι → Law V) (ha : ∀ i, (A i).mass = 1) :
    ∃ M : Law V, M.mass = 1 ∧ ∀ i, ∀ x ∈ P.cell i, ∀ y ∈ P.cell i,
      M.dropMass x y = (A i).dropMass x y ∧ M.cost x y = (A i).cost x y := by
  obtain ⟨M, hm, hd⟩ := joint_on P A ha univ
  refine ⟨M, hm, ?_⟩
  intro i x hx y hy
  have hi := hd i (mem_univ i)
  exact ⟨hi x hx y hy, by rw [← Law.drop_add, ← Law.drop_add (A i), hi x hx y hy, hi y hy x hx]⟩

#print axioms joint_mass
#print axioms joint_left
#print axioms joint_right
#print axioms joint_on
#print axioms joint_all

end GNRS.Extend
