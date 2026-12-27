import Proofs.Combinatorics.GNRSTilesPoleFlow

/-!
# Removing each spoke from an ordinary row

Cut the cyclic order at its spoke. All supported ordinary positions
now come after that spoke. Expanding the balanced row shows that its
two mixed sums cancel, leaving just the ordinary comparison sum.
-/

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph Disc Column Column.Spin Depth

universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {L M : List V}
  {x y z a b : V} {S T : Set V} {c d : V → V → ℤ}

namespace Pole

variable {D : Rotation (cone G L)}

/-- The spoke comes first among actual neighbors. -/
def First (D : Rotation (cone G L)) : Prop :=
  ∀ x ∈ L, ∀ y, G.Adj x y → D.rank (some x) none < D.rank (some x) (some y)

theorem first (D : Rotation (cone G L)) :
    First (D.shift (fun v => D.rank v none)) := by
  intro x m y e
  refine lt_of_le_of_ne (D.first (fun _ => none) (some x) (some y)) ?_
  intro h
  have ne : (none : Option V) = some y := D.inj (some x) m e (shift_same h)
  contradiction

/-- The order restricted to the old vertices. -/
def rank (D : Rotation (cone G L)) (x y : V) := D.rank (some x) (some y)

theorem First.ordinary (h : First D) (u : Partial G L c) (v : Partial G L d) (x : V) :
    pair (D.rank (some x)) (lift c (some x)) (lift d (some x)) =
      pair (rank D x) (c x) (d x) := by
  have np (i : V) : -(∑ j, c x j) * d x i *
      sign (D.rank (some x) none) (D.rank (some x) (some i)) =
      -(∑ j, c x j) * d x i := by
    by_cases m : x ∈ L
    · by_cases e : G.Adj x i
      · rw [sign_lt (h x m i e),mul_one]
      simp [v.support x i e]
    simp [u.balance x m]
  have pn (i : V) : c x i * -(∑ j, d x j) *
      sign (D.rank (some x) (some i)) (D.rank (some x) none) =
      -(c x i * -(∑ j, d x j)) := by
    by_cases m : x ∈ L
    · by_cases e : G.Adj x i
      · rw [sign_gt (h x m i e),mul_neg_one]
      simp [u.support x i e]
    simp [v.balance x m]
  simp only [pair,Fintype.sum_option,lift,sign_self,mul_zero,zero_add,np,pn,
    Finset.sum_add_distrib,Finset.sum_neg_distrib,rank]
  simp_rw [← Finset.mul_sum,← Finset.sum_mul]
  ring

/-- The only extra term belongs to the pole itself. -/
theorem First.all (h : First D) (u : Partial G L c) (v : Partial G L d) :
    ∑ x, pair (rank D x) (c x) (d x) =
      -pair (D.rank none) (lift c none) (lift d none) := by
  have eq := D.flat _ _ u.route v.route
  rw [Fintype.sum_option] at eq
  simp_rw [h.ordinary u v] at eq
  omega

#print axioms First
#print axioms first
#print axioms rank
#print axioms First.ordinary
#print axioms First.all

end Pole
end GNRS.Tiles
