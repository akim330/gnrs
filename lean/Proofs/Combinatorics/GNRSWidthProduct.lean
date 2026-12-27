import Proofs.Combinatorics.GNRSWidthFrozen

/-!
# Independent gluing of two random assignments

The operation is pointwise in slots. A chain on each side records
the columns which must still be represented as thresholds. The
prescribed interface is contained in both chains, so joining the
two assignments can first align their threshold columns and then
extend their remaining traces.
-/

noncomputable section
open scoped Classical
namespace GNRS.Width
open Assembly Finset

variable {V : Type*} {I : Type} {i j : I} {s : Finset I} {X Y : Set V}
  {P : Trial (I → Law V)} {A B C : I → Law V} {m g : ℝ} {x y : V}

theorem Trial.commute {α β : Type*} (P : Trial α) (Q : Trial β) (f : α → β → ℝ) :
    P.E (fun a => Q.E (f a)) = Q.E (fun b => P.E (fun a => f a b)) := by
  simp only [Trial.E, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- The two regions and the columns carried as thresholds in each slot. -/
structure Fork (I : Type) (V : Type*) where
  left : Set V
  right : Set V
  markedL : I → Set V
  markedR : I → Set V

namespace Fork

variable [Fintype V] (K : Fork I V) (Q : Trial (I → Law V))

/-- Apply the deterministic coupling independently in each slot. -/
def combine (A B : I → Law V) (i : I) : Law V :=
  join K.left K.right (K.markedL i) (K.markedR i) (A i) (B i)

/-- Independent sibling assignments, with their common traces aligned. -/
def glue (P Q : Trial (I → Law V)) : Trial (I → Law V) :=
  P.bind (fun A => Q.map (K.combine A))

theorem glue_E (P Q : Trial (I → Law V)) (f : (I → Law V) → ℝ) :
    (K.glue P Q).E f = P.E (fun A => Q.E (fun B => f (K.combine A B))) := by
  rw [glue, Trial.bind_E]
  rfl

theorem glue_E_right (P Q : Trial (I → Law V)) (f : (I → Law V) → ℝ) :
    (K.glue P Q).E f = Q.E (fun B => P.E (fun A => f (K.combine A B))) := by
  rw [K.glue_E]
  exact Trial.commute P Q _

theorem glue_all {Q : Trial (I → Law V)} {p : (I → Law V) → Prop}
    (h : ∀ a b, p (K.combine (P.val a) (Q.val b))) : (K.glue P Q).All p := by
  rintro ⟨a, b⟩
  exact h a b

/-- Compatibility over every realization of the independent draws. -/
def Ready (P Q : Trial (I → Law V)) : Prop :=
  ∀ a b i, Joinable K.left K.right (K.markedL i) (K.markedR i)
    (P.val a i) (Q.val b i)

variable {K Q}

theorem Ready.left (h : K.Ready P Q) (a b i) :
    (K.combine (P.val a) (Q.val b) i).AgreeOn (P.val a i) K.left :=
  (h a b i).spec.left

theorem Ready.right (h : K.Ready P Q) (a b i) :
    (K.combine (P.val a) (Q.val b) i).AgreeOn (Q.val b i) K.right :=
  (h a b i).spec.right

theorem Ready.chains (h : K.Ready P Q) (i : I) :
    (K.glue P Q).All fun C => Chain (C i) (K.markedL i ∪ K.markedR i) :=
  K.glue_all fun a b => (h a b i).spec.chain

theorem Ready.rise_left (h : K.Ready P Q) (hx : x ∈ K.left) (hy : y ∈ K.left)
    (rise : P.All fun A => Rising (A i) x y) :
    (K.glue P Q).All fun C => Rising (C i) x y :=
  K.glue_all fun a b => (rise a).transfer (h.left a b i).below hx hy

theorem Ready.rise_right (h : K.Ready P Q) (hx : x ∈ K.right) (hy : y ∈ K.right)
    (rise : Q.All fun B => Rising (B i) x y) :
    (K.glue P Q).All fun C => Rising (C i) x y :=
  K.glue_all fun a b => (rise b).transfer (h.right a b i).below hx hy

/-- The frozen slot's centering identity survives adding an independent
sibling, since the other slots are glued without this one. -/
theorem Ready.center_left (h : K.Ready P Q) (hx : x ∈ K.left)
    (center : Centered P i x m) : Centered (K.glue P Q) i x m := by
  intro F free
  rw [K.glue_E_right]
  apply Trial.eq
  intro b
  let G := fun A => F (K.combine A (Q.val b))
  have skip : Ignores i G := by
    intro A B same
    apply free
    intro j ne
    unfold combine
    rw [same j ne]
  apply Eq.trans _ (center G skip)
  apply Trial.congr
  intro a
  rw [(h.left a b i).oneMass hx]

theorem Ready.center_right (h : K.Ready P Q) (hx : x ∈ K.right)
    (center : Centered Q i x m) : Centered (K.glue P Q) i x m := by
  intro F free
  rw [K.glue_E]
  apply Trial.eq
  intro a
  let G := fun B => F (K.combine (P.val a) B)
  have skip : Ignores i G := by
    intro A B same
    apply free
    intro j ne
    unfold combine
    rw [same j ne]
  apply Eq.trans _ (center G skip)
  apply Trial.congr
  intro b
  rw [(h.right a b i).oneMass hx]

#print axioms glue_E
#print axioms glue_E_right
#print axioms glue_all
#print axioms Ready
#print axioms Ready.left
#print axioms Ready.right
#print axioms Ready.chains
#print axioms Ready.rise_left
#print axioms Ready.rise_right
#print axioms Ready.center_left
#print axioms Ready.center_right
#print axioms Trial.commute

end Fork
end GNRS.Width
