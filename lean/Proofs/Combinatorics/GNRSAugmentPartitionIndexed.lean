import Proofs.Combinatorics.GNRSAugmentPartition
import Mathlib.Data.Fintype.Card

/-!
# The partition with a fixed family of major endpoints

The path indices need not be consecutive integers. Positive original
separation already forces the major endpoints to be distinct. After
the deletion step, the original paths still have differently colored
ends, and the transfer to a majority equivalent family uses only the
colors of the new endpoints.
-/

namespace GNRS.Augment
open Finset
open scoped Classical

variable {C T I : Type*} [DecidableEq C]
    {bit : C → T → Bool} {P S P₀ : Finset C} {X : Finset T} {k l t : ℕ}
    {a b a' b' : I → T}

omit [DecidableEq C] in
/-- A positive distance lower bound rules out coincident marks. -/
lemma injective_major (hl : 1 ≤ l) (far : Pairwise fun i j => l ≤ d bit P (a i) (a j)) :
    Function.Injective a := by
  intro i j eq
  by_contra ne
  have h := far ne
  have zero : d bit P (a i) (a j) = 0 :=
    d_zero_iff_forall.mpr fun _ _ => congrArg _ eq
  omega

/-- Use one major endpoint per path index as the set of marks. -/
theorem partition_indexed [Fintype I] (bit : C → T → Bool)
    (hk : 1 ≤ k) (hl : 1 ≤ l) (ht : t ≤ k-1) (sub : P₀ ⊆ P)
    (lost : (P \ P₀).card ≤ 2*k-1) (size : X.card ≤ 2*(k-1)+(t+1))
    (mem : ∀ i, a i ∈ X) (num : Fintype.card I = k-1)
    (far : Pairwise fun i j => 2*k*l ≤ d bit P (a i) (a j)) :
    ∃ S ⊆ P₀, (P \ S).card ≤ (2*k-1)*l ∧ Spaced bit S X l ∧
      ∀ x y, 2*k*l ≤ d bit P x y → l ≤ d bit S x y := by
  let M := univ.image a
  have im : M ⊆ X := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact mem i
  have inj : Function.Injective a :=
    injective_major (Nat.mul_pos (Nat.mul_pos (by decide) hk) hl) far
  have card : M.card = k-1 := by
    rw [show M = univ.image a from rfl,card_image_of_injective _ inj,card_univ,num]
  refine partition bit hk hl ht sub lost size im card ?_
  intro x hx y hy ne
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  obtain ⟨j,_,rfl⟩ := mem_image.mp hy
  exact far (fun eq => ne (congrArg a eq))

/-- The original paths are diverse for the partition left after
deletion. Their major endpoints have distinct colors, and no minor end
has the color of its own major end. -/
theorem partition_pairs [Fintype I] (bit : C → T → Bool)
    (hk : 1 ≤ k) (hl : 1 ≤ l) (ht : t ≤ k-1) (sub : P₀ ⊆ P)
    (lost : (P \ P₀).card ≤ 2*k-1) (size : X.card ≤ 2*(k-1)+(t+1))
    (mem : ∀ i, a i ∈ X) (num : Fintype.card I = k-1)
    (far : Pairwise fun i j => 2*k*l ≤ d bit P (a i) (a j))
    (ab : ∀ i, 2*k*l ≤ d bit P (a i) (b i)) :
    ∃ S ⊆ P₀, (P \ S).card ≤ (2*k-1)*l ∧ Spaced bit S X l ∧
      (∀ i, color bit S (a i) ≠ color bit S (b i)) ∧
      Pairwise (fun i j => color bit S (a i) ≠ color bit S (a j)) := by
  obtain ⟨S,keep,h,spaced,retain⟩ := partition_indexed bit hk hl ht sub lost size mem num far
  have diff (x y) (large : 2*k*l ≤ d bit P x y) : color bit S x ≠ color bit S y := by
    intro eq
    have zero := d_zero_iff.mpr eq
    have bound := retain x y large
    omega
  exact ⟨S,keep,h,spaced,fun i => diff _ _ (ab i),fun _ _ ne => diff _ _ (far ne)⟩

/-- Arbitrary new minor endpoints suffice, provided the path ends have
distinct colors. The major colors are inherited from the original paths.
This includes the case in which some paths are unchanged. -/
theorem Spaced.recover (spaced : Spaced bit S X l)
    (far : Pairwise fun i j => color bit S (a i) ≠ color bit S (a j))
    (left : ∀ i, a' i ∈ X) (right : ∀ i, b' i ∈ X)
    (different : ∀ i, color bit S (a' i) ≠ color bit S (b' i))
    (same : ∀ i, color bit S (a' i) = color bit S (a i)) :
    (∀ i, l ≤ d bit S (a' i) (b' i)) ∧ Pairwise (fun i j => l ≤ d bit S (a' i) (a' j)) := by
  refine ⟨fun i => spaced.of_ne (left i) (right i) (different i),?_⟩
  intro i j ne
  exact spaced.of_ne (left i) (left j) fun e => far ne ((same i).symm.trans (e.trans (same j)))

#print axioms injective_major
#print axioms partition_indexed
#print axioms partition_pairs
#print axioms Spaced.recover

end GNRS.Augment
