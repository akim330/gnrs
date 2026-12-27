import Proofs.Combinatorics.GNRSDepthSew
import Proofs.Combinatorics.GNRSEarRendition

/-!
# The two banks of a cut ear

An ambient patch meets the society on the old rim. Adding the
ear to that patch leaves exactly the revised rim in common with
the surviving society. Every original edge lives on one bank.
-/

noncomputable section
open scoped Classical
namespace GNRS.Ear
open SimpleGraph Disc Depth List

universe u
variable {V : Type u} {G : SimpleGraph V} {S D E K : Set V} {a c x y : V}
  {L P W O : List V} {k d : ℕ} {F R : Set (List V)}

namespace Peel
variable (h : Peel G S L a c W O P D E) (meet : K ∩ S = nodes L)
include h

theorem disk_sub : nodes P ∪ D ⊆ S := by
  rw [h.cover]
  exact Set.union_subset_union Set.Subset.rfl Set.subset_union_left

theorem banks : (K ∪ (nodes P ∪ D)) ∪ (nodes P ∪ E) = K ∪ S := by
  rw [h.cover]
  ext
  simp only [Set.mem_union]
  tauto

theorem on_side (hx : x ∈ S) (hy : y ∈ S) (e : G.Adj x y) :
    (x ∈ nodes P ∪ D ∧ y ∈ nodes P ∪ D) ∨ (x ∈ nodes P ∪ E ∧ y ∈ nodes P ∪ E) := by
  rw [h.cover] at hx hy
  have notDE : ¬(x ∈ D ∧ y ∈ E) := fun p => h.blocked ⟨_,p.1,_,p.2,e⟩
  have notED : ¬(x ∈ E ∧ y ∈ D) := fun p => h.blocked ⟨_,p.2,_,p.1,e.symm⟩
  simp only [Set.mem_union] at *
  tauto

theorem interval (disk : Disc.Patch G (nodes P ∪ D) (P.reverse ++ W) F) :
    Interval L P W O a c :=
  ⟨h.nd,h.order,h.chord.first,h.chord.last,h.first,h.second,disk.nd,h.next_nd⟩

include meet

theorem old_meet : K ∩ (nodes P ∪ D) = nodes (Depth.segment a W c) := by
  have away : Disjoint (nodes P ∪ D) E :=
    Set.disjoint_left.mpr (fun _ t e => t.elim
      (fun p => Set.disjoint_left.mp h.off p (.inr e)) (fun l => Set.disjoint_left.mp h.apart l e))
  have old := meet.trans (rotated_nodes h.order)
  ext x
  constructor
  · rintro ⟨kx,dx⟩
    have mem := old.subset (show x ∈ K ∩ S from ⟨kx,h.disk_sub dx⟩)
    simp [Depth.segment] at mem ⊢
    exact mem.imp_right (fun m => m.imp_right (fun r =>
      r.resolve_right (fun o => Set.disjoint_left.mp away dx (h.right o))))
  · intro m
    simp [Depth.segment] at m
    refine ⟨(old.superset ?_).1,?_⟩
    · simp only [mem_nodes,List.mem_cons,List.mem_append]
      tauto
    rcases m with rfl | rfl | w
    · exact .inl h.chord.start
    · exact .inl h.chord.finish
    · exact .inr (h.left w)

theorem new_meet : (K ∪ (nodes P ∪ D)) ∩ (nodes P ∪ E) = nodes (P ++ O) := by
  have old := meet.trans (rotated_nodes h.order)
  rw [nodes_append]
  ext x
  constructor
  · rintro ⟨kx,px|ex⟩
    · exact .inl px
    rcases kx with kx|px|dx
    · have m := old.subset (show x ∈ K ∩ S from ⟨kx,h.smaller.subset (.inr ex)⟩)
      simp only [mem_nodes,List.mem_cons,List.mem_append] at m
      rcases m with rfl|w|rfl|o
      · exact .inl h.chord.start
      · exact (Set.disjoint_left.mp h.apart (h.left w) ex).elim
      · exact .inl h.chord.finish
      · exact .inr o
    · exact .inl px
    · exact (Set.disjoint_left.mp h.apart dx ex).elim
  rintro (p|o)
  · exact ⟨.inr (.inl p),.inl p⟩
  exact ⟨.inl (old.superset (by simp [o])).1,.inr (h.right o)⟩

#print axioms disk_sub
#print axioms banks
#print axioms on_side
#print axioms interval
#print axioms old_meet
#print axioms new_meet

end Peel
end GNRS.Ear
