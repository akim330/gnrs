import Proofs.Combinatorics.GNRSDepthFaceCount
import Proofs.Combinatorics.GNRSDiscFaces

/-!
# The cyclic sides of a simple polygon

At any vertex of a polygon of length at least three, the
predecessor and successor are distinct and are its only neighbors.
The side relation connects the listed vertices. These results also
apply when the polygon is given the opposite orientation.
-/

noncomputable section
open scoped Classical
namespace GNRS.Depth
open SimpleGraph Vortex

universe u
variable {V : Type u}

variable {J A B : Type*} {G : SimpleGraph V}
open Relation

open Disc
variable {L : List A} {x y z : A}


/-- Connectivity under any relation that can follow each cyclic step. -/
theorem list_chain {R : A → A → Prop} (step : ∀ x y, Next L x y → EqvGen R x y)
    (hx : x ∈ L) (hy : y ∈ L) : EqvGen R x y := by
  let rec to_first (i : Fin L.length) :
      EqvGen R (L.get ⟨0,i.pos⟩) (L.get i) := by
    by_cases h : i.val = 0
    · have eq : (⟨0,i.pos⟩ : Fin L.length) = i := Fin.ext h.symm
      rw [eq]
      exact .refl _
    let b : Fin L.length := ⟨i.val - 1,by omega⟩
    have eq : b.val + 1 = i.val := by change i.val - 1 + 1 = i.val; omega
    exact .trans _ _ _ (to_first b) (step _ _ (Next.get L b i eq))
  termination_by i.val
  decreasing_by exact Nat.lt_of_succ_le eq.le
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hx
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hy
  exact .trans _ _ _ (.symm _ _ (to_first i)) (to_first j)

/-- An undirected side of a listed polygon. -/
def Border (L : List A) (x y : A) := Next L x y ∨ Next L y x

namespace Border

theorem symm (h : Border L x y) : Border L y x := Or.symm h

theorem left (h : Border L x y) : x ∈ L := h.elim Next.left Next.right

theorem right (h : Border L x y) : y ∈ L := h.symm.left

theorem ne (h : Border L x y) (nd : L.Nodup) : x ≠ y :=
  h.elim (fun e => e.ne nd) (fun e => (e.ne nd).symm)

theorem chain (hx : x ∈ L) (hy : y ∈ L) : EqvGen (Border L) x y :=
  list_chain (fun _ _ h => .rel _ _ (.inl h)) hx hy

/-- The two possible neighbors are exactly the two cyclic steps. -/
theorem pair (nd : L.Nodup) (long : 3 ≤ L.length) (hx : x ∈ L) :
    ∃ y z, y ≠ z ∧ ∀ v, Border L x v ↔ v = y ∨ v = z := by
  obtain ⟨y,hy⟩ := Next.out (by omega) hx
  obtain ⟨z,hz⟩ := Next.incoming (by omega) hx
  refine ⟨y,z,fun eq => hy.asymm nd long (eq ▸ hz),fun v => ⟨?_,?_⟩⟩
  · exact fun h => h.imp (fun e => e.succ hy nd) (fun e => e.pred hz nd)
  rintro (rfl | rfl)
  · exact .inl hy
  · exact .inr hz

theorem turn (nd : L.Nodup) (long : 3 ≤ L.length) (xy : Border L x y) :
    ∃! z, Border L x z ∧ z ≠ y := by
  obtain ⟨u,v,ne,h⟩ := pair nd long xy.left
  rcases (h y).mp xy with rfl | rfl
  · exact ⟨v,⟨(h v).mpr (.inr rfl),ne.symm⟩,fun _ e => ((h _).mp e.1).resolve_left e.2⟩
  exact ⟨u,⟨(h u).mpr (.inl rfl),ne⟩,fun _ e => ((h _).mp e.1).resolve_right e.2⟩

end Border

#print axioms list_chain
#print axioms Border
#print axioms Border.symm
#print axioms Border.left
#print axioms Border.right
#print axioms Border.ne
#print axioms Border.chain
#print axioms Border.pair
#print axioms Border.turn

end GNRS.Depth
