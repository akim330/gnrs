module

public import Proofs.Combinatorics.GNRSAssemblyPadded

/-!
# One choice of padded partitions at finitely many scales

In §§7–8 of `Papers/gnrs-article.tex`, choose the outer random
partitions before any cell bits or launch coefficients. Only finitely
many dyadic scales occur for a given host. The event of padding a
whole ball lifts to this product with exactly its original mass.
-/

@[expose] public section

noncomputable section
namespace GNRS.Assembly.Schedule
open Finset
open scoped Classical

/-- The finite grid of scales may be empty. The definition of the
labels off that grid is arbitrary and no diameter bound is used there. -/
theorem partitions {V : Type*} [Fintype V] {d : V → V → ℝ} {α π η : ℝ}
    (pad : Padding d α π) (J : Finset ℤ) (hη : 0 < η) :
    ∃ (Ω : Type) (_ : Fintype Ω) (w : Ω → ℝ) (label : Ω → ℤ → V → V),
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∀ i z, z ∈ J → ∀ x y, label i z x = label i z y → d x y ≤ η * 2^z) ∧
      ∀ z ∈ J, ∀ x, ∃ good : Finset Ω, π ≤ ∑ i ∈ good, w i ∧
        ∀ i ∈ good, ∀ y, d x y ≤ α * (η * 2^z) → label i z y = label i z x := by
  choose Ω fin p lab pos one diam good using fun z : J =>
    pad (η * 2^z.val) (by positivity)
  let _ : DecidableEq J := fun a b => Classical.propDecidable (a = b)
  obtain ⟨w,nn,mass,test⟩ := Draws.product p pos one
  let label (t : ∀ z, Ω z) (z : ℤ) := if hz : z ∈ J then lab ⟨z,hz⟩ (t ⟨z,hz⟩) else id
  refine ⟨∀ z, Ω z,_,w,label,nn,mass,?_,?_⟩
  · intro i z hz x y
    simp only [label,dite_eq_left hz]
    exact diam ⟨z,hz⟩ _ _ _
  intro z hz x
  let j : J := ⟨z,hz⟩
  obtain ⟨S,lo,ball⟩ := good j x
  refine ⟨univ.filter fun t => t j ∈ S,?_,?_⟩
  · have e := test j (fun a => if a ∈ S then 1 else 0)
    simp only [mul_ite,mul_one,mul_zero,← sum_filter,filter_mem_eq_inter,univ_inter] at e
    exact lo.trans e.ge
  · intro i hi y near
    simp only [label,dite_eq_left hz]
    exact ball _ (mem_filter.mp hi).2 _ near
end GNRS.Assembly.Schedule
