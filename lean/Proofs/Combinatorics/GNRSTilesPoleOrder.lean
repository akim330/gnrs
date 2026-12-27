import Proofs.Combinatorics.GNRSTilesRotation

/-!
# Moving the two boundary incidences to the front of a rotation

Keep the comparison of two interior edges. Reverse the comparison
of two boundary edges. Put every boundary edge before every interior
edge. For balanced flows, mixed comparisons contribute zero, since
the sum on either part is the negative of the sum on the other.
-/

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph Disc Column Column.Spin Depth

universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {L M : List V}
  {x y z a b : V} {S T : Set V} {c d : V → V → ℤ}

namespace Pole

variable (r : V → ℕ) (W : Set V)

/-- Reverse the incidences in W and put that block first. -/
def move (x : V) : ℕ :=
  if x ∈ W then Finset.univ.sup r - r x else Finset.univ.sup r + 1 + r x

theorem earlier (i : x ∈ W) (j : y ∉ W) : move r W x < move r W y := by
  rw [move,move,ite_eq_left i,ite_eq_right j]
  omega

theorem injective (h : move r W x = move r W y) : r x = r y := by
  have u : r x ≤ Finset.univ.sup r := Finset.le_sup (f := r) (Finset.mem_univ _)
  have v : r y ≤ Finset.univ.sup r := Finset.le_sup (f := r) (Finset.mem_univ _)
  unfold move at h
  split_ifs at h <;> omega

theorem backwards (i : x ∈ W) (j : y ∈ W) :
    sign (move r W x) (move r W y) = -sign (r x) (r y) := by
  have u : r x ≤ Finset.univ.sup r := Finset.le_sup (f := r) (Finset.mem_univ _)
  have v : r y ≤ Finset.univ.sup r := Finset.le_sup (f := r) (Finset.mem_univ _)
  rw [move,move,ite_eq_left i,ite_eq_left j]
  unfold sign
  split_ifs <;> omega

/-- Restrict a row to the specified incidences. -/
def restrict (W : Set V) (f : V → ℤ) (x : V) : ℤ := if x ∈ W then f x else 0

theorem term (f g : V → ℤ) (x y : V) :
    f x * g y * sign (move r W x) (move r W y) =
      restrict Wᶜ f x * restrict Wᶜ g y * sign (r x) (r y) -
      restrict W f x * restrict W g y * sign (r x) (r y) +
      restrict W f x * g y - f x * restrict W g y := by
  by_cases i : x ∈ W <;> by_cases j : y ∈ W
  · rw [backwards r W i j]
    simp only [restrict,Set.mem_compl_iff,i,j,ite_true,not_true_eq_false,ite_false]
    ring
  · rw [sign_lt (earlier r W i j)]
    simp [restrict,i,j]
  · rw [sign_gt (earlier r W j i)]
    simp [restrict,i,j]
  have eq : sign (move r W x) (move r W y) = sign (r x) (r y) := by
    rw [move,move,ite_eq_right i,ite_eq_right j]
    unfold sign
    split_ifs <;> omega
  simp [restrict,i,j,eq]

theorem local_pair (f g : V → ℤ) (hf : ∑ i, f i = 0) (hg : ∑ i, g i = 0) :
    pair (move r W) f g =
      pair r (restrict Wᶜ f) (restrict Wᶜ g) - pair r (restrict W f) (restrict W g) := by
  unfold pair
  simp only [term,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  simp_rw [← Finset.mul_sum,hg,mul_zero,Finset.sum_const_zero,← Finset.sum_mul,hf]
  ring

#print axioms move
#print axioms earlier
#print axioms injective
#print axioms backwards
#print axioms restrict
#print axioms term
#print axioms local_pair

end Pole
end GNRS.Tiles
