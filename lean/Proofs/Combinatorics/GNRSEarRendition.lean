import Proofs.Combinatorics.GNRSEarExact
import Proofs.Combinatorics.GNRSDepthCuts
import Proofs.Combinatorics.GNRSSteinerScattering

/-!
# A cylindrical rendition by removing polygonal ears

An ear replaces an open segment W of the boundary by the interior
of a separating path P. The removed disk has explicit oriented faces.
The surviving society includes P and the old opposite arc O. A finite
sequence of such replacements ends with bounded transactions across
every cut of the final rim, in the sense of GNRS.Depth.Bounded.
-/

noncomputable section
namespace GNRS.Ear
open SimpleGraph Disc List

variable {V : Type*} {G : SimpleGraph V} {S D E : Set V} {a c : V}
  {L P W O : List V} {k : ℕ}

/-- The two sides of the cut meet precisely on the path P. The
induced subgraphs agree on the path, whose edges are genuine graph
edges. The disjoint open arcs are W in D and O in E. -/
structure Peel (G : SimpleGraph V) (S : Set V) (L : List V)
    (a c : V) (W O P : List V) (D E : Set V) : Prop where
  nd : L.Nodup
  order : L ~r (a :: (W ++ c :: O))
  first : W ≠ []
  second : O ≠ []
  chord : Chord G a c P
  cover : S = nodes P ∪ (D ∪ E)
  left : nodes W ⊆ D
  right : nodes O ⊆ E
  off : Disjoint (nodes P) (D ∪ E)
  apart : Disjoint D E
  blocked : ¬ Touch G D E

/-- Recursive record of the ear disks and the final vortex. -/
inductive Rendition (G : SimpleGraph V) (k : ℕ) : Set V → List V → Prop
  | vortex {S : Set V} {L : List V} (nd : L.Nodup) (long : 3 ≤ L.length)
      (inside : nodes L ⊆ S)
      (depth : Depth.Bounded (Steiner.internal G S) L.get k) : Rendition G k S L
  | peel {S D E : Set V} {a c : V} {L W O P : List V} {F : Set (List V)}
      (cut : Peel G S L a c W O P D E)
      (disk : Patch G (nodes P ∪ D) (P.reverse ++ W) F)
      (rest : Rendition G k (nodes P ∪ E) (P ++ O)) : Rendition G k S L

namespace Peel

variable (h : Peel G S L a c W O P D E)
include h

lemma smaller : nodes P ∪ E ⊂ S := by
  obtain ⟨w,hw⟩ := List.exists_mem_of_ne_nil _ h.first
  have dw := h.left hw
  rw [h.cover]
  refine ⟨Set.union_subset_union Set.Subset.rfl Set.subset_union_right,?_⟩
  intro back
  rcases back (.inr (.inl dw)) with hp | he
  · exact Set.disjoint_left.mp h.off hp (.inl dw)
  · exact Set.disjoint_left.mp h.apart dw he

lemma ne : a ≠ c := by
  have n := h.order.nodup_iff.mp h.nd
  exact fun eq => (List.nodup_cons.mp n).1 (by simp [eq])

lemma next_long : 3 ≤ (P ++ O).length := by
  obtain ⟨T,e⟩ := path_form h.chord.first h.chord.last h.ne
  have n := List.length_pos_iff.mpr h.second
  simp [e]
  omega

lemma next_nd : (P ++ O).Nodup := by
  have n := h.order.nodup_iff.mp h.nd
  have no := (n.of_cons.sublist (List.sublist_append_right ..)).of_cons
  exact List.nodup_append'.mpr ⟨h.chord.nd,no,fun _ hp ho =>
    Set.disjoint_left.mp h.off hp (.inr (h.right ho))⟩

lemma next_inside : nodes (P ++ O) ⊆ nodes P ∪ E := by
  rw [nodes_append]
  exact Set.union_subset_union Set.Subset.rfl h.right

lemma next_robust [Finite V] (r : Robust G S (nodes L)) :
    Robust G (nodes P ∪ E) (nodes (P ++ O)) := by
  intro A sub n
  rw [nodes_append] at sub
  have toE : A ⊆ E := fun _ hx => (sub hx).1.resolve_left (fun k => (sub hx).2 (.inl k))
  have away : A ⊆ S \ nodes L := by
    intro x hx
    refine ⟨by rw [h.cover]; exact .inr (.inr (toE hx)),?_⟩
    rw [rotated_nodes h.order]
    intro old
    simp only [mem_nodes,List.mem_cons,List.mem_append] at old
    rcases old with rfl|w|rfl|o
    · exact (sub hx).2 (.inl h.chord.start)
    · exact Set.disjoint_left.mp h.apart (h.left w) (toE hx)
    · exact (sub hx).2 (.inl h.chord.finish)
    · exact (sub hx).2 (.inr o)
  refine (r A away n).trans_le (Set.ncard_le_ncard ?_)
  rintro x ⟨⟨sx,nx⟩,y,hy,e⟩
  refine ⟨⟨?_,nx⟩,y,hy,e⟩
  rw [h.cover] at sx
  rcases sx with hp|hd|he
  · exact .inl hp
  · exact (h.blocked ⟨x,hd,y,toE hy,e⟩).elim
  · exact .inr he

end Peel

#print axioms Peel
#print axioms Rendition
#print axioms Peel.smaller
#print axioms Peel.ne
#print axioms Peel.next_long
#print axioms Peel.next_nd
#print axioms Peel.next_inside
#print axioms Peel.next_robust
end GNRS.Ear
