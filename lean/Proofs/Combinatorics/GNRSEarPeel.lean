import Proofs.Combinatorics.GNRSEarBanks

/-!
# Cutting the disk out of the ambient graph

The stable chord and the whole inner bank avoid all compressed
pieces. The oriented faces supplied by the disk theorem therefore
serve unchanged in the original graph. The other side supplies the
local no-cross condition for the newly exposed path.
-/

noncomputable section
namespace GNRS.Ear
open SimpleGraph Disc Set List

variable {V : Type*} {G H : SimpleGraph V} {S Z F K : Set V}
  {w : Arcs V} {L P : List V} {J : Set (List V)}

lemma agree_patch (h : Patch H S L J) (same : ∀ x ∈ S, ∀ y ∈ S, G.Adj x y ↔ H.Adj x y) :
    Patch G S L J := by
  refine ⟨h.toFaces,h.nd,h.long,h.inside,?_,?_,h.euler⟩
  · intro x hx
    obtain ⟨y,hy,A,s,c,ax,ay⟩ := h.access x hx
    exact ⟨y,hy,A,s,c.mono (fun u v e => (same _ (s u.property) _ (s v.property)).mpr e),ax,ay⟩
  intro x y
  rw [h.uses]
  unfold Arrow
  constructor
  · rintro ⟨sx,sy,e,n⟩
    exact ⟨sx,sy,e.imp_left (same _ sx _ sy).mpr,n⟩
  rintro ⟨sx,sy,e,n⟩
  exact ⟨sx,sy,e.imp_left (same _ sx _ sy).mp,n⟩

namespace Selected

variable (s : Selected G S L w Z H K F P)
include s

lemma peel (outer : w.band w.O ≠ []) :
    Peel G S L w.a w.c w.W (w.band w.O) P
      (w.innerBank H K P) (w.outside H S K P) := by
  refine ⟨s.nd,s.old,s.inner,outer,s.chord,?_,s.split.left_sub,?_,?_,?_,s.cut_edges⟩
  · have inside := s.disk.trans (s.sub.trans s.ambient)
    unfold Arcs.outside
    grind
  · rw [Arcs.band,nodes_append,nodes_append]
    exact union_subset (union_subset (subset_union_right.trans s.flank_off) s.contacts_off)
      (subset_union_left.trans s.flank_off)
  · rw [Set.disjoint_left]
    rintro v hp (d|e)
    · exact (bank_sub H _ _ d).2 hp
    exact e.2 (.inl hp)
  exact Set.disjoint_left.mpr (fun _ d e => e.2 (.inr d))

lemma patch [Finite V] (outer : w.band w.O ≠ []) :
    ∃ J, Patch G (nodes P ∪ w.innerBank H K P) (P.reverse ++ w.W) J := by
  have f := s.split.flip.right_frame
  rw [nodes_reverse] at f
  obtain ⟨T,eq⟩ := path_form s.chord.first s.chord.last (s.peel outer).ne
  have long : 3 ≤ (P.reverse ++ w.W).length := by
    have n := List.length_pos_iff.mpr s.inner
    simp [eq]
    omega
  obtain ⟨J,h⟩ := f.cuts.patch long
  exact ⟨J,agree_patch h fun _ hx _ hy => s.same _ (s.disk hx) _ (s.sub (s.disk hy))⟩

lemma shelter [Finite V] (outer : w.band w.O ≠ []) :
    let R := nodes P ∪ w.outside H S K P
    Shelter G R (Z ∩ R) (w.center P) w.O H (nodes P ∪ w.outerBank H K P) w.Y := by
  let R := nodes P ∪ w.outside H S K P
  have cut := s.peel outer
  refine ⟨(w.rotated P w.O).nodup_iff.mp cut.next_nd,
    s.split.right_frame.clear.rotated (w.rotated P w.Y),?_,?_,?_,?_⟩
  · exact fun _ h => s.on_local ⟨s.sub h.1,h.2⟩
  · rw [Arcs.center,nodes_append,nodes_append]
    have c := s.center
    rw [Arcs.core_nodes] at c
    rintro v ((a|p)|b)
    · exact ⟨c (.inl (.inl a)),.inr (s.flank_off (.inl a))⟩
    · exact ⟨s.path p,.inl p⟩
    exact ⟨c (.inr b),.inr (s.flank_off (.inr b))⟩
  · exact fun _ h => s.contacts ⟨h.1,h.2.1⟩
  rintro u ⟨zu,_⟩ v rv e
  have k := s.kept _ zu _ (cut.smaller.1 rv) e
  have adj := (s.same _ zu _ k).mp e
  refine ⟨s.on_local ⟨k,rv⟩,adj,?_⟩
  intro out
  obtain ⟨y,hy,q⟩ := s.access v (s.exit _ zu _ k adj (fun z => out ⟨z,rv⟩))
  exact ⟨y,hy,q.mono (fun _ t => ⟨.inr (s.wall t),fun m => (s.guard t).2 m.1⟩)⟩

end Selected

#print axioms agree_patch
#print axioms Selected.peel
#print axioms Selected.patch
#print axioms Selected.shelter
end GNRS.Ear
