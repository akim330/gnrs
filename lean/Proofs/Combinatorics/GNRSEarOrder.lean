import Proofs.Combinatorics.GNRSEarAvoid
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.List.FinRange

/-!
# Passing between rim positions and ordered sublists

The order of three marked points is preserved by a rotation of the
ambient rim. The list formulation also handles replacing an unmarked
arc, since only the order of marked points is involved.
-/

noncomputable section
namespace GNRS.Ear
open Disc List

variable {V : Type*} {L R : List V} {i j k l : Fin L.length} {x y z : V}

lemma indices (nd : L.Nodup) (J : List (Fin L.length)) :
    J.map L.get <+ L ↔ J.Pairwise (· < ·) := by
  have eq : J.map L.get <+ L ↔ J <+ List.finRange L.length := by
    conv => lhs; rhs; rw [← List.map_get_finRange L]
    refine ⟨fun h => ?_,fun h => h.map L.get⟩
    obtain ⟨K,t,e⟩ := List.sublist_map_iff.mp h
    exact (List.map_injective_iff.mpr nd.injective_get e).symm ▸ t
  rw [eq]
  refine ⟨fun h => (List.pairwise_lt_finRange _).sublist h,fun h => ?_⟩
  let f : Fin J.length → Fin (List.finRange L.length).length :=
    fun a => Fin.cast (List.length_finRange.symm) (J.get a)
  have m : StrictMono f := fun a b ab => List.pairwise_iff_get.mp h a b ab
  apply List.sublist_iff_exists_fin_orderEmbedding_get_eq.mpr
  exact ⟨OrderEmbedding.ofStrictMono f m,fun a => by rw [List.get_finRange]; rfl⟩

lemma pair_indices (nd : L.Nodup) :
    [L.get i,L.get j] <+ L ↔ i < j := by
  simpa using indices nd [i,j]

lemma triple_indices (nd : L.Nodup) :
    [L.get i,L.get j,L.get k] <+ L ↔ i < j ∧ j < k := by
  change [i,j,k].map L.get <+ L ↔ _
  rw [indices nd]
  simp
  omega

lemma four_indices (nd : L.Nodup) :
    [L.get i,L.get j,L.get k,L.get l] <+ L ↔ i < j ∧ j < k ∧ k < l := by
  change [i,j,k,l].map L.get <+ L ↔ _
  rw [indices nd]
  simp
  omega

/-- A word appearing on the rim in cyclic order. -/
def Subcycle (P L : List V) : Prop := ∃ Q, P ~r Q ∧ Q <+ L

lemma Subcycle.rotated {P : List V} (h : Subcycle P L) (rot : L ~r R) :
    Subcycle P R := by
  obtain ⟨Q,r,s⟩ := h
  have move : Relation.Comp List.Sublist List.IsRotated Q R := ⟨L,s,rot⟩
  rw [← List.comp_isRotated_sublist] at move
  obtain ⟨U,t,k⟩ := move
  exact ⟨U,r.trans t,k⟩

lemma Subcycle.grow {P : List V} (h : Subcycle P L) (s : L <+ R) :
    Subcycle P R := by
  obtain ⟨Q,r,t⟩ := h
  exact ⟨Q,r,t.trans s⟩

lemma subcycle_three : Subcycle [x,y,z] L ↔
    [x,y,z] <+ L ∨ [y,z,x] <+ L ∨ [z,x,y] <+ L := by
  constructor
  · rintro ⟨Q,r,s⟩
    obtain ⟨n,t,rfl⟩ := List.isRotated_iff_mod.mp r
    change n ≤ 3 at t
    rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 by omega) with rfl | rfl | rfl | rfl
    · exact .inl s
    · exact .inr (.inl s)
    · exact .inr (.inr s)
    · change [x,y,z].rotate [x,y,z].length <+ L at s
      rw [List.rotate_length] at s
      exact .inl s
  rintro (s|s|s)
  · exact ⟨_,List.IsRotated.refl _,s⟩
  · exact ⟨[y,z,x],⟨1,rfl⟩,s⟩
  · exact ⟨[z,x,y],⟨2,rfl⟩,s⟩

lemma subcycle_indices (nd : L.Nodup) :
    Subcycle [L.get i,L.get j,L.get k] L ↔ Bend.Between i j k := by
  rw [subcycle_three,triple_indices nd,triple_indices nd,triple_indices nd]
  rfl

#print axioms indices
#print axioms pair_indices
#print axioms triple_indices
#print axioms four_indices
#print axioms Subcycle
#print axioms Subcycle.rotated
#print axioms Subcycle.grow
#print axioms subcycle_three
#print axioms subcycle_indices
end GNRS.Ear
