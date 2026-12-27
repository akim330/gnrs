import Proofs.Combinatorics.GNRSDepthFan

/-!
# Connected vertex links in a fan

At a rim vertex, every incident triangle also contains the pole.
At the pole, consecutive rim positions are linked by their common
triangle. Thus the triangles form a coherent family of faces.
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

namespace Fan
variable {p u v : A} (nd : L.Nodup) (long : 3 ≤ L.length) (off : p ∉ L)


theorem corner (h : Next L x y) : Disc.Corner (fan p L) p x y :=
  ⟨_,mem h,last _ _ _,first _ _ _⟩

include long in
theorem inc : Inc (fan p L) x y ↔ Border L x y ∨ x = p ∧ y ∈ L ∨ x ∈ L ∧ y = p := by
  simp only [Inc,uses long,Border]
  tauto

include long off in
theorem neighbor (h : Inc (fan p L) p x) : x ∈ L := by
  rcases (inc long).mp h with k | h | h
  · exact k.right
  · exact h.2
  exact (off h.1).elim

include long in
theorem contact (h : Inc (fan p L) x y) (ne : x ≠ p) : x ∈ L := by
  rcases (inc long).mp h with k | h | h
  · exact k.left
  · exact (ne h.1).elim
  exact h.1

include long in
theorem rim_link (h : Inc (fan p L) x y) (ne : x ≠ p) : Joins (fan p L) x y p := by
  rcases (inc long).mp h with (k|k) | h | ⟨_,rfl⟩
  · exact .rel _ _ ⟨_,mem k,second _ _ _,last _ _ _⟩
  · exact .symm _ _ (.rel _ _ ⟨_,mem k,first _ _ _,second _ _ _⟩)
  · exact (ne h.1).elim
  exact .refl _

include long off in
theorem link (h : Inc (fan p L) x y) (k : Inc (fan p L) x z) :
    Joins (fan p L) x y z := by
  by_cases eq : x = p
  · subst x
    exact list_chain (fun _ _ e => .rel _ _ (corner e))
      (neighbor long off h) (neighbor long off k)
  exact .trans _ _ _ (rim_link long h eq) (.symm _ _ (rim_link long k eq))

include nd long off in
theorem faces [Finite A] : Faces (fan p L) := by
  refine ⟨(Set.toFinite _).image _,?_,?_,?_,fun _ _ _ => link long off⟩
  · rintro _ ⟨⟨x,y⟩,h,rfl⟩
    exact simple nd off h
  · rintro _ ⟨⟨x,y⟩,_,rfl⟩
    exact le_rfl
  rintro a b _ _ ⟨⟨x,y⟩,h,rfl⟩ ⟨⟨u,v⟩,k,rfl⟩ e m
  exact unique nd off h k e m

#print axioms corner
#print axioms inc
#print axioms neighbor
#print axioms contact
#print axioms rim_link
#print axioms link
#print axioms faces

end Fan
end GNRS.Depth
