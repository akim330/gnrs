import Proofs.Combinatorics.GNRSWidthProduct

/-!
# Carrying conditional lower bounds through a fork

On a single side the entire random vector of total column
integrals is unchanged in distribution. A one-column lower
bound on one side becomes a pair lower bound across the fork
by fixing the other side first.
-/

noncomputable section
open scoped Classical
namespace GNRS.Width
open Assembly Finset

variable {V : Type*} {I : Type} {i j : I} {s : Finset I} {X Y : Set V}
  {P : Trial (I → Law V)} {A B C : I → Law V} {m g : ℝ} {x y : V}

namespace Fork.Ready
variable [Fintype V] [Fintype I] {K : Fork I V} {Q : Trial (I → Law V)}
  (h : K.Ready P Q)
include h

theorem total_left (a b) (hx : x ∈ K.left) :
    total (K.combine (P.val a) (Q.val b)) x = total (P.val a) x :=
  sum_congr rfl fun i _ => (h.left a b i).oneMass hx

theorem total_right (a b) (hx : x ∈ K.right) :
    total (K.combine (P.val a) (Q.val b)) x = total (Q.val b) x :=
  sum_congr rfl fun i _ => (h.right a b i).oneMass hx

theorem on_left (hx : x ∈ K.left) (hy : y ∈ K.left) (f : ℝ → ℝ → ℝ) :
    (K.glue P Q).E (fun B => f (total B x) (total B y)) =
      P.E (fun B => f (total B x) (total B y)) := by
  rw [K.glue_E]
  apply Trial.congr
  intro a
  apply Trial.eq
  intro b
  rw [h.total_left a b hx, h.total_left a b hy]

theorem on_right (hx : x ∈ K.right) (hy : y ∈ K.right) (f : ℝ → ℝ → ℝ) :
    (K.glue P Q).E (fun B => f (total B x) (total B y)) =
      Q.E (fun B => f (total B x) (total B y)) := by
  rw [K.glue_E_right]
  apply Trial.congr
  intro b
  apply Trial.eq
  intro a
  rw [h.total_right a b hx, h.total_right a b hy]

theorem spread_left (hx : x ∈ K.left) (lower : Spread P x g) :
    Spread (K.glue P Q) x g :=
  fun t => (lower t).trans_eq (h.on_left hx hx (fun u _ => |t + u|)).symm

theorem spread_right (hx : x ∈ K.right) (lower : Spread Q x g) :
    Spread (K.glue P Q) x g :=
  fun t => (lower t).trans_eq (h.on_right hx hx (fun u _ => |t + u|)).symm

theorem separate_left (hx : x ∈ K.left) (hy : y ∈ K.left) (lower : Separate P x y g) :
    Separate (K.glue P Q) x y g :=
  fun t => (lower t).trans_eq (h.on_left hx hy (fun u v => |t + (u - v)|)).symm

theorem separate_right (hx : x ∈ K.right) (hy : y ∈ K.right) (lower : Separate Q x y g) :
    Separate (K.glue P Q) x y g :=
  fun t => (lower t).trans_eq (h.on_right hx hy (fun u v => |t + (u - v)|)).symm

/-- A uniform-offset estimate is sufficient when the second point
is recorded independently on the other side. -/
theorem across_left (hx : x ∈ K.left) (hy : y ∈ K.right) (lower : Spread P x g) :
    Separate (K.glue P Q) x y g := by
  intro t
  rw [K.glue_E_right]
  apply Trial.le
  intro b
  apply (lower (t - total (Q.val b) y)).trans_eq
  apply Trial.congr
  intro a
  rw [h.total_left a b hx, h.total_right a b hy]
  congr 1
  ring

theorem across_right (hx : x ∈ K.right) (hy : y ∈ K.left) (lower : Spread Q x g) :
    Separate (K.glue P Q) x y g := by
  intro t
  rw [K.glue_E]
  apply Trial.le
  intro a
  apply (lower (t - total (P.val a) y)).trans_eq
  apply Trial.congr
  intro b
  rw [h.total_right a b hx, h.total_left a b hy]
  congr 1
  ring

#print axioms total_left
#print axioms total_right
#print axioms on_left
#print axioms on_right
#print axioms spread_left
#print axioms spread_right
#print axioms separate_left
#print axioms separate_right
#print axioms across_left
#print axioms across_right

end Fork.Ready
end GNRS.Width
