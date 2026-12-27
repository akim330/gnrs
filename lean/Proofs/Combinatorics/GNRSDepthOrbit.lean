import Proofs.Combinatorics.GNRSDepthIncidences

/-!
# The flag orbit at a vertex

Use arbitrary labels for the flags. Crossing an edge at a fixed
endpoint exchanges exactly the two flags of that directed edge.
The hypothesis on links supplies a path of corners joining any
two incident edges. Thus these moves generate equal tails.
-/

noncomputable section
open scoped Classical
namespace GNRS.Depth
open SimpleGraph Vortex

universe u
variable {V : Type u}

variable {J A B : Type*} {G : SimpleGraph V}
open Relation

namespace Tiles
variable (T : Tiles G J)

variable {I : Type*} (e : T.Flag ≃ I)


/-- Conjugate a move to the chosen flag labels. -/
def move (f : T.Flag → T.Flag) (i : I) := e (f (e.symm i))

theorem decode (f : T.Flag → T.Flag) (i : I) : e.symm (T.move e f i) = f (e.symm i) :=
  e.symm_apply_apply _

theorem encode (f : T.Flag → T.Flag) (i : T.Flag) : T.move e f (e i) = e (f i) :=
  congrArg (e ∘ f) (e.symm_apply_apply i)

theorem twice (f : T.Flag → T.Flag) (h : Function.Involutive f) :
    Function.Involutive (T.move e f) := by
  intro i
  apply e.symm.injective
  rw [T.decode,T.decode,h]

theorem derange (f : T.Flag → T.Flag) (h : ∀ i, f i ≠ i) (i : I) : T.move e f i ≠ i := by
  intro eq
  have m := T.decode e f i
  rw [eq] at m
  exact h _ m.symm

/-- The generating steps for a vertex orbit. -/
def step (i j : I) : Prop := T.move e Flag.change i = j ∨ T.move e Flag.around i = j

theorem pair (i j : I) (ht : (e.symm i).tail = (e.symm j).tail)
    (hd : (e.symm i).head = (e.symm j).head) :
    j = i ∨ j = T.move e Flag.change i := by
  rcases (e.symm i).same_tail (e.symm j) ht hd with h | h
  · exact .inl (e.symm.injective h)
  exact .inr (e.symm.injective (h.trans (T.decode e _ i).symm))

theorem around (i j : I) (ht : (e.symm i).tail = (e.symm j).tail)
    (hm : (e.symm i).mark = (e.symm j).mark) :
    j = i ∨ j = T.move e Flag.around i := by
  rcases (e.symm i).same_mark (e.symm j) ht hm with h | h
  · exact .inl (e.symm.injective h)
  exact .inr (e.symm.injective (h.trans (T.decode e _ i).symm))

theorem equal_tail (i j : I) (h : EqvGen (T.step e) i j) : (e.symm i).tail = (e.symm j).tail := by
  induction h with
  | rel i j h =>
    rcases h with rfl | rfl <;> rw [T.decode] <;> rfl
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih jh => exact ih.trans jh

theorem orbit (i j : I) (h : (e.symm i).tail = (e.symm j).tail) : EqvGen (T.step e) i j := by
  let x := (e.symm i).tail
  let p (y : V) (a : I) := (e.symm a).tail = x ∧ (e.symm a).head = y
  have adj : G.Adj x (e.symm j).head := by
    unfold x
    rw [h]
    exact T.edge (e.symm j).mem
  refine lift_chain p ?_ ?_ (T.link (T.edge (e.symm i).mem) adj) ⟨rfl,rfl⟩ ⟨h.symm,rfl⟩
  · rintro y a b ⟨ha,ka⟩ ⟨hb,kb⟩
    rcases T.pair e a b (ha.trans hb.symm) (ka.trans kb.symm) with rfl | rfl
    · exact .refl _
    exact .rel _ _ (.inl rfl)
  rintro y z ⟨f,hy,hz⟩
  let a : T.Flag := ⟨x,y,f,hy⟩
  let b : T.Flag := ⟨x,z,f,hz⟩
  refine ⟨e a,e b,?_,?_,?_⟩
  · unfold p
    rw [e.symm_apply_apply]
    exact ⟨rfl,rfl⟩
  · unfold p
    rw [e.symm_apply_apply]
    exact ⟨rfl,rfl⟩
  rcases a.same_mark b rfl rfl with eq | eq
  · rw [eq]
    exact .refl _
  exact .rel _ _ (.inr ((T.encode e _ a).trans (congrArg e eq.symm)))

#print axioms move
#print axioms decode
#print axioms encode
#print axioms twice
#print axioms derange
#print axioms step
#print axioms pair
#print axioms around
#print axioms equal_tail
#print axioms orbit

end Tiles
end GNRS.Depth
