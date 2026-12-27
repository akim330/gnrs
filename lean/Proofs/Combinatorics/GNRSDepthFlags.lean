import Proofs.Combinatorics.GNRSDepthOrbit

/-!
# The cellular map of a closed tiling

The incident endpoint, the opposite endpoint and the face label
give a flag. Along a directed edge either of the two possible
flags can be marked. Two distinct neighbors on the same polygon
at a vertex are consecutive in the corresponding corner graph,
independently of which marks were selected.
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


/-- The labeled permutation given by a fixed-point-free matching. -/
def perm (f : T.Flag → T.Flag) (h : Function.Involutive f) : Equiv.Perm I :=
  ⟨T.move e f,T.move e f,T.twice e f h,T.twice e f h⟩

theorem other_end (i : I) : (e.symm (T.move e Flag.across i)).tail = (e.symm i).head := by
  rw [T.decode]
  rfl

theorem onto (x y : V) (h : G.Adj x y) :
    ∃ i, (e.symm i).tail = x ∧ (e.symm (T.move e Flag.across i)).tail = y := by
  obtain ⟨f,hf⟩ := T.cover h
  let a : T.Flag := ⟨x,y,f,hf⟩
  refine ⟨e a,?_⟩
  rw [T.other_end,e.symm_apply_apply]
  exact ⟨rfl,rfl⟩

/-- The three involutions on labeled flags. -/
def drawing : FlagMap G I where
  a := T.perm e Flag.across Flag.twice_across
  b := T.perm e Flag.change Flag.twice_change
  c := T.perm e Flag.around Flag.twice_around
  aa := T.twice e _ Flag.twice_across
  bb := T.twice e _ Flag.twice_change
  cc := T.twice e _ Flag.twice_around
  ab i := by
    change T.move e Flag.across (T.move e Flag.change i) =
      T.move e Flag.change (T.move e Flag.across i)
    apply e.symm.injective
    simp only [T.decode,Flag.commute]
  fa := T.derange e _ Flag.across_ne
  fb := T.derange e _ Flag.change_ne
  fc := T.derange e _ Flag.around_ne
  tail i := (e.symm i).tail
  adj i := by
    change G.Adj _ (e.symm (T.move e Flag.across i)).tail
    rw [T.other_end]
    exact T.edge (e.symm i).mem
  onto := T.onto e
  pair i j ht hh := by
    change (e.symm (T.move e Flag.across i)).tail = (e.symm (T.move e Flag.across j)).tail at hh
    rw [T.other_end,T.other_end] at hh
    exact T.pair e i j ht hh
  vertex i j := ⟨T.orbit e i j,T.equal_tail e i j⟩

/-- The unmarked sides of an edge are exactly the side switches
of any chosen mark on it. -/
theorem allowed (i : I) (x : T.Flag) (ht : (T.drawing e).tail i = x.tail)
    (hh : (T.drawing e).tail ((T.drawing e).a i) = x.head) :
    e x = i ∨ e x = (T.drawing e).b i := by
  apply (T.drawing e).pair i (e x)
  · change _ = (e.symm (e x)).tail
    rwa [e.symm_apply_apply]
  change _ = (e.symm (T.move e Flag.across (e x))).tail
  rwa [T.other_end,e.symm_apply_apply]

/-- Two sides at a corner can be witnessed in the old graph with
arbitrary choices of marks. -/
theorem angle {x y z : V} {f : J} (hy : T.side f x y) (hz : T.side f x z)
    (ne : y ≠ z) (i j : I)
    (it : (T.drawing e).tail i = x) (ih : (T.drawing e).tail ((T.drawing e).a i) = y)
    (jt : (T.drawing e).tail j = x) (jh : (T.drawing e).tail ((T.drawing e).a j) = z) :
    (T.drawing e).Corner i j := by
  let a : T.Flag := ⟨x,y,f,hy⟩
  let b : T.Flag := ⟨x,z,f,hz⟩
  have eq : b = a.around :=
    (a.same_mark b rfl rfl).resolve_left (fun h => ne (congrArg Flag.head h.symm))
  exact ⟨e a,e b,T.allowed e i a it ih,T.allowed e j b jt jh,
    (T.encode e _ a).trans (congrArg e eq.symm)⟩

#print axioms perm
#print axioms other_end
#print axioms onto
#print axioms drawing
#print axioms allowed
#print axioms angle

end Tiles
end GNRS.Depth
