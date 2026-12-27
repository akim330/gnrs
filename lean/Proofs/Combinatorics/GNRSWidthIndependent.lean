import Proofs.Combinatorics.GNRSWidthTrial

/-!
# Independent finite draws

The conditional calculation used for a chosen interval is an
invariance under exchanging that coordinate with an independent
copy. The exchange is a weight-preserving involution even for
different sample spaces in the various coordinates.
-/

noncomputable section
open scoped Classical
namespace GNRS.Width
open Finset

namespace Trial
variable {I : Type} [Fintype I] {α : Type*} (P : I → Trial α)

/-- Independent draws with a common output type. -/
def independent : Trial (I → α) where
  Ω := ∀ i, (P i).Ω
  finite := inferInstance
  w z := ∏ i, (P i).w (z i)
  pos z := prod_pos fun i _ => (P i).pos _
  total := by
    rw [← Fintype.prod_sum (fun i => (P i).w)]
    simp only [Trial.total, prod_const_one]
  val z i := (P i).val (z i)

theorem independent_all {p : (I → α) → Prop}
    (h : ∀ z : ∀ i, (P i).Ω, p (fun i => (P i).val (z i))) :
    (independent P).All p := h

private abbrev Rows := ∀ i, (P i).Ω

/-- Swap the distinguished draw with a fresh copy. -/
private def swap (i : I) :
    Rows P × (P i).Ω ≃ Rows P × (P i).Ω :=
  let f := fun z : Rows P × (P i).Ω => (Function.update z.1 i z.2, z.1 i)
  have inv : Function.Involutive f := by
    rintro ⟨z, r⟩
    simp [f]
  ⟨f, f, inv, inv⟩

private theorem swap_mass (i : I) (z : Rows P) (r : (P i).Ω) :
    (∏ j, (P j).w (Function.update z i r j)) * (P i).w (z i) =
      (∏ j, (P j).w (z j)) * (P i).w r := by
  have other : (∏ j ∈ univ.erase i, (P j).w (Function.update z i r j)) =
      ∏ j ∈ univ.erase i, (P j).w (z j) := by
    apply prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (mem_erase.mp hj).1]
  rw [← mul_prod_erase univ (fun j => (P j).w (Function.update z i r j)) (mem_univ i),
    ← mul_prod_erase univ (fun j => (P j).w (z j)) (mem_univ i),
    other, Function.update_self]
  ring

/-- Averaging over an extra draw for coordinate `i` does not alter
the joint expectation. This form is useful for lower bounds uniform
in all the other draws. -/
theorem refresh (i : I) (F : (I → α) → ℝ) :
    (independent P).E F =
      (independent P).E (fun x => (P i).E (fun a => F (Function.update x i a))) := by
  let value (z : Rows P) := fun j => (P j).val (z j)
  let weight (z : Rows P) := ∏ j, (P j).w (z j)
  let cost (e : Rows P × (P i).Ω) :=
    weight e.1 * (P i).w e.2 * F (value e.1)
  calc
    _ = ∑ e, cost e := by
      rw [Fintype.sum_prod_type]
      change (∑ z : Rows P, weight z * F (value z)) = _
      apply sum_congr rfl
      intro z _
      simp only [cost, ← sum_mul, ← mul_sum, Trial.total, mul_one]
    _ = ∑ e, cost (swap P i e) := ((swap P i).sum_comp cost).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      change _ = ∑ z : Rows P, weight z *
        ∑ r, (P i).w r * F (Function.update (value z) i ((P i).val r))
      apply sum_congr rfl
      intro z _
      rw [mul_sum]
      apply sum_congr rfl
      intro r _
      have ev : value (Function.update z i r) =
          Function.update (value z) i ((P i).val r) := by
        funext j
        by_cases h : j = i
        · subst j
          simp [value]
        · simp [value, h]
      change weight (Function.update z i r) * (P i).w (z i) *
        F (value (Function.update z i r)) = _
      rw [ev, ← mul_assoc, show weight (Function.update z i r) * (P i).w (z i) =
        weight z * (P i).w r from swap_mass P i z r]

theorem marginal (i : I) (f : α → ℝ) :
    (independent P).E (fun x => f (x i)) = (P i).E f := by
  rw [refresh P i]
  simp only [Function.update_self, Trial.const]

#print axioms independent
#print axioms independent_all
#print axioms swap
#print axioms swap_mass
#print axioms refresh
#print axioms marginal

end Trial
end GNRS.Width
