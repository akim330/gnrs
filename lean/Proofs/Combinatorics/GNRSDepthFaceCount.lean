import Proofs.Combinatorics.GNRSDepthFlags

/-!
# The tile count is the face count

Side and corner moves preserve a flag's tile. Conversely the
polygon links all its vertices, and the two flags on any of its
corners are linked by a corner move. Thus the face quotient is
in bijection with the original tiles, even without an orientation.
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


theorem preserves (i j : I) (h : (T.drawing e).Step ∅ i j) :
    (e.symm i).mark = (e.symm j).mark := by
  change T.move e Flag.across i = j ∨ T.move e Flag.around i = j ∨ _ at h
  rcases h with rfl | rfl | ⟨_,bad⟩
  · rw [T.decode]
    rfl
  · rw [T.decode]
    rfl
  exact False.elim bad

/-- The tile of a flag depends only on its face class. -/
def tile : (T.drawing e).faces ∅ → J :=
  Quot.lift (fun i => (e.symm i).mark) (T.preserves e)

/-- Polygon connectivity gives all the flag moves within the face. -/
theorem walks (i j : I) (h : (e.symm i).mark = (e.symm j).mark) :
    (T.drawing e).dual ∅ i j := by
  let f := (e.symm i).mark
  let p (x : V) (a : I) := (e.symm a).mark = f ∧ (e.symm a).tail = x
  have hit : T.side f (e.symm j).tail (e.symm j).head := by
    unfold f
    rw [h]
    exact (e.symm j).mem
  refine lift_chain p ?_ ?_ (T.polygon (e.symm i).mem hit) ⟨rfl,rfl⟩ ⟨h.symm,rfl⟩
  · rintro x u v ⟨mu,tu⟩ ⟨mv,tv⟩
    rcases T.around e u v (tu.trans tv.symm) (mu.trans mv.symm) with rfl | rfl
    · exact .refl _
    exact (T.drawing e).dual_c _
  intro x y hxy
  let a : T.Flag := ⟨x,y,f,hxy⟩
  refine ⟨e a,T.move e Flag.across (e a),?_,?_,(T.drawing e).dual_a _⟩
  · unfold p
    rw [e.symm_apply_apply]
    exact ⟨rfl,rfl⟩
  unfold p
  rw [T.decode,e.symm_apply_apply]
  exact ⟨rfl,rfl⟩

theorem bijective : Function.Bijective (T.tile e) := by
  constructor
  · intro a b
    exact Quot.induction_on₂ a b (fun i j h =>
      Quot.eqvGen_sound (T.walks e i j h))
  intro f
  obtain ⟨x,y,h⟩ := T.used f
  let a : T.Flag := ⟨x,y,f,h⟩
  refine ⟨(T.drawing e).face ∅ (e a),?_⟩
  change (e.symm (e a)).mark = f
  rw [e.symm_apply_apply]

theorem face_count : Nat.card ((T.drawing e).faces ∅) = Nat.card J :=
  Nat.card_congr (Equiv.ofBijective (T.tile e) (T.bijective e))

theorem euler_eq {g : ℕ} (eq : Nat.card V + Nat.card J + g = G.edgeSet.ncard + 2) :
    Nat.card V + Nat.card ((T.drawing e).faces ∅) + g = G.edgeSet.ncard + 2 := by
  rwa [T.face_count]

/-- Finite ordinal labels for use in the cellular core declarations. -/
def labels [Finite V] [Finite J] : T.Flag ≃ Fin (Nat.card T.Flag) :=
  Finite.equivFin _

#print axioms preserves
#print axioms tile
#print axioms walks
#print axioms bijective
#print axioms face_count
#print axioms euler_eq
#print axioms labels

end Tiles
end GNRS.Depth
