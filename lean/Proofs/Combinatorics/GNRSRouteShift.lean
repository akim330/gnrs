import Proofs.Combinatorics.GNRSRouteTails
import Proofs.Combinatorics.GNRSBendMove

/-!
# Carrying a crooked transaction through rerouting

Every arm keeps its own target, so there is a canonical new reserve
for each *old* label. This file gives the correspondence between
the old chord set and the actual new matching on the rim.
-/

noncomputable section
open scoped Classical
namespace GNRS.Route
open SimpleGraph Disc Bend Set Mark

variable {V : Type*} {n : ℕ} {G H : SimpleGraph V} {f : Fin n → V}
  {M : Family n} {U : Boxes V n} {I : Set V} {r : Mark M → V}
  {p q : Chord n} {x : V}

namespace Initial

/-- Any placement of the arms sharing the original targets. -/
abbrev Placement (H : SimpleGraph V) (f : Fin n → V) (M : Family n)
    (U : Boxes V n) (r : Mark M → V) := Rack H (Set.range f) (targets M U) r

variable (Q : Placement H f M U r)

/-- Extend the current position map by the identity away from the
old marked labels. No injectivity is asserted off the labels. -/
def portAt (i : Fin n) : Fin n :=
  if h : Marked M i then Q.foot ⟨i,h⟩ else i

lemma at_mark (i : Mark M) : portAt Q i = Q.foot i := dite_eq_left i.property

def imageChord (p : Chord n) := p.image (portAt Q)

def newFamily := M.image (imageChord Q)

lemma belongs (hp : p ∈ M) : imageChord Q p ∈ newFamily Q :=
  Finset.mem_image_of_mem _ hp

lemma used {a : Fin n} (h : Marked (newFamily Q) a) :
    ∃ i, Q.foot i = a := by
  obtain ⟨q,hq,u⟩ := h
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq
  obtain ⟨b,hb,e⟩ := Finset.mem_image.mp u
  let i : Mark M := ⟨b,p,hp,hb⟩
  exact ⟨i,(at_mark Q i).symm.trans e⟩

lemma shift_inj (x y : Fin n) (hx : Marked M x) (hy : Marked M y)
    (e : portAt Q x = portAt Q y) : x = y := by
  have z : Q.foot ⟨x,hx⟩ = Q.foot ⟨y,hy⟩ := by
    rw [← at_mark,← at_mark]
    exact e
  exact congrArg Subtype.val (Q.foot_inj z)

lemma new_size (m : Matching M) : (newFamily Q).card = M.card :=
  (m.reindex (shift_inj Q)).2

/-- Moving one endpoint at a time preserves the marked cyclic order
as soon as the protected continuations have been constructed. -/
lemma shifted (A : Initial H f M U r) (w : Packing G H f M U)
    (m : Crooked M) (b : Band G H I f) (t : Rack.Moves A.paths Q)
    (nonempty : 0 < M.card) : Crooked (newFamily Q) := by
  obtain ⟨p,hp⟩ := Finset.card_pos.mp nonempty
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < p.card by rw [m.two _ hp]; decide)
  refine (m.reindex ⟨x,p,hp,hx⟩ (shift_inj Q) ?_).1
  intro i j k hi hj hk h
  let a : Mark M := ⟨i,hi⟩
  let c : Mark M := ⟨j,hj⟩
  let d : Mark M := ⟨k,hk⟩
  change Between (portAt Q a) (portAt Q c) (portAt Q d)
  rw [at_mark,at_mark,at_mark]
  apply Rack.moves_order b (A.tails w m b) t
  rw [A.feet b,A.feet b,A.feet b]
  exact h

/-- Carry an old reserve assignment forward to the new chord names. -/
def push (W : Boxes V n) (q : Chord n) : Box V :=
  W (Function.invFunOn (imageChord Q) (M : Set (Chord n)) q)

lemma push_apply (W : Boxes V n) (m : Matching M) (hp : p ∈ M) :
    push Q W (imageChord Q p) = W p := by
  have inj : Set.InjOn (imageChord Q) M := Finset.card_image_iff.mp (new_size Q m)
  exact congrArg W (inj.leftInvOn_invFunOn hp)


#print axioms Placement
#print axioms portAt
#print axioms at_mark
#print axioms imageChord
#print axioms newFamily
#print axioms belongs
#print axioms used
#print axioms shift_inj
#print axioms new_size
#print axioms shifted
#print axioms push
#print axioms push_apply

end Initial
end GNRS.Route
