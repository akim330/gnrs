import Proofs.Combinatorics.GNRSDepthSplitLinks

/-!
# The Euler count under an edge subdivision

The two old darts disappear. The two new edges each contribute
two darts. The fresh vertex pays for this increase exactly.
-/

noncomputable section
open scoped Classical
namespace GNRS.Depth
open SimpleGraph Vortex

universe u
variable {V : Type u}

open Relation Disc
variable {J K W : Type u} {P : J → V → V → Prop} {Q : K → V → V → Prop}
  {S T : Set V} {d e n : ℕ} {x y z t u v : V} {i j k : J}


/-- The pair of darts of an edge. -/
def twins (x y : V) := {a : V × V | Ends x y a.1 a.2}

theorem twins_count (ne : x ≠ y) : (twins x y).ncard = 2 := by
  have eq : twins x y = {(x,y), (y,x)} := by
    ext ⟨a,b⟩
    simp only [twins,Set.mem_ofPred_eq,Ends,Set.mem_insert_iff,Set.mem_singleton_iff,Prod.mk.injEq]
    grind
  rw [eq,Set.ncard_pair (fun e => ne (Prod.mk.inj e).1)]

namespace Mesh
variable (M : Mesh S P d) (edge : Side P x y) (fresh : z ∉ S)
include M fresh

theorem fresh_pair (x : V) : Disjoint (arrows P) (twins x z) := by
  rw [Set.disjoint_left]
  rintro ⟨u,v⟩ (h : Side P u v) (k : Ends x z u v)
  rcases k with ⟨_,rfl⟩ | ⟨_,rfl⟩
  · exact fresh (M.last h)
  exact fresh (M.first h)

include edge

theorem split_count [Finite V] :
    (arrows (splitEdge P x y z)).ncard = (arrows P).ncard + 2 := by
  let A := arrows P \ twins x y
  have eq : arrows (splitEdge P x y z) = A ∪ (twins x z ∪ twins y z) := by
    ext ⟨u,v⟩
    change Side (splitEdge P x y z) u v ↔ _
    rw [Split.sides,Split]
    exact or_congr Iff.rfl (and_iff_right edge)
  have sub : twins x y ⊆ arrows P := by
    rintro ⟨u,v⟩ (k : Ends x y u v)
    rcases k with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact edge
    exact M.reverse edge
  have left : Disjoint A (twins x z ∪ twins y z) :=
    (Set.disjoint_union_right.mpr ⟨M.fresh_pair fresh _,M.fresh_pair fresh _⟩).mono_left
      Set.sdiff_subset
  have xz : x ≠ z := fun e => fresh (e ▸ M.first edge)
  have yz : y ≠ z := fun e => fresh (e ▸ M.last edge)
  have xy := M.ne edge
  have right : Disjoint (twins x z) (twins y z) := by
    rw [Set.disjoint_left]
    rintro ⟨u,v⟩ (h : Ends x z u v) (k : Ends y z u v)
    unfold Ends at h k
    grind
  have old : A.ncard + (twins x y).ncard = (arrows P).ncard :=
    Set.ncard_sdiff_add_ncard_of_subset sub
  rw [twins_count xy] at old
  rw [eq,Set.ncard_union_eq left,Set.ncard_union_eq right,twins_count xz,twins_count yz]
  omega

#print axioms twins
#print axioms twins_count
#print axioms fresh_pair
#print axioms split_count

end Mesh
end GNRS.Depth
