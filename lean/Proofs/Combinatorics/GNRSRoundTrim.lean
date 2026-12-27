import Proofs.Combinatorics.GNRSRoundMenger

/-!
# Cutting out the open portions of two paths

Trim the two paths at consecutive contacts with the old rims.
Each resulting open segment avoids both circuits. It belongs to
the inner side of the first and the outer side of the second.
-/

noncomputable section
open scoped Classical
namespace GNRS.Round
open SimpleGraph Disc Column Set

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {D : Rotation G}
  {x y z a b c d u v : V} {L M N O P Q W U X Y : List V} {A B S T : Set V}

open Depth Depth.Strip List
namespace Sheet

variable {C : Sheet D S L} {H : Sheet D S O}

lemma remain (C : Sheet D S L) (sub : A ⊆ S \ nodes L) (conn : (G.induce A).Connected)
    (ha : a ∈ A) (hx : x ∈ A) (h : a ∈ C.face) : x ∈ C.face := by
  apply propagate (P := fun i => i ∈ C.face) conn ha h _ hx
  exact fun _ i _ j e v => C.interior (sub j).1 (C.off_edge v (sub i).2 e).symm

omit [Fintype V] in
lemma trim (c : (G.induce A).Connected) (f : (A ∩ nodes L).Nonempty)
    (g : (A ∩ nodes O).Nonempty) (sep : Disjoint (nodes L) (nodes O)) :
    ∃ a ∈ A ∩ nodes L, ∃ b ∈ A ∩ nodes O, ∃ P, Line G a b (Depth.segment a P b) ∧
      nodes P ⊆ A \ (nodes L ∪ nodes O) := by
  obtain ⟨_,hx⟩ := f
  obtain ⟨_,hy⟩ := g
  obtain ⟨a,ha,b,hb,m⟩ := transition c hx hy sep (R := nodes L ∪ nodes O) Set.inter_subset_right
  let T := A \ (nodes L ∪ nodes O)
  have p : Via G (insert a (insert b T)) a b :=
    (m.mono (Set.subset_insert _ _ |>.trans (Set.subset_insert _ _))).via (by simp) (by simp)
  have ab : a ≠ b := fun e => Set.disjoint_left.mp sep ha.2 (e.symm ▸ hb.2)
  obtain ⟨P,h,u⟩ := p.line
  obtain ⟨W,rfl⟩ := path_form h.first h.last ab
  refine ⟨a,ha,b,hb,W,h,?_⟩
  intro z hz
  have n := h.nd
  rw [nodup_cons,nodup_append'] at n
  have za : z ≠ a := by rintro rfl; exact n.1 (mem_append_left _ hz)
  have zb : z ≠ b := by rintro rfl; exact n.2.2.2 hz mem_cons_self
  exact (u (mem_cons_of_mem _ (mem_append_left _ hz)) |>.resolve_left za).resolve_left zb

lemma radial_of_line (m : Line G a b (Depth.segment a P b))
    (ha : a ∈ L) (hb : b ∈ O) (h : nodes P ⊆ S \ (nodes L ∪ nodes O))
    (back : nodes O ⊆ C.face) (front : Disjoint (nodes L) H.face) :
    C.Radial H a b P := by
  have t : Disjoint (nodes L) (nodes O) := front.mono_right (fun _ u => H.rim u)
  refine ⟨m,?_⟩
  have c : (G.induce (nodes (a :: P))).Connected :=
    chain_connected (List.IsChain.left_of_append
      (show ((a :: P) ++ [b]).IsChain G.Adj from m.chain)) (by simp)
  have d : (G.induce (nodes (P ++ [b]))).Connected :=
    chain_connected (show (P ++ [b]).IsChain G.Adj from m.chain.tail) (by simp)
  have l : nodes (a :: P) ⊆ S \ nodes O := by
    intro z m
    rcases List.mem_cons.mp m with rfl|p
    · exact ⟨C.inside ha,Set.disjoint_left.mp t ha⟩
    exact ⟨(h p).1,fun u => (h p).2 (.inr u)⟩
  have r : nodes (P ++ [b]) ⊆ S \ nodes L := by
    intro z m
    rcases List.mem_append.mp m with p|p
    · exact ⟨(h p).1,fun u => (h p).2 (.inl u)⟩
    obtain rfl := List.mem_singleton.mp p
    exact ⟨H.inside hb,Set.disjoint_right.mp t hb⟩
  intro z m
  have inP : z ∈ nodes (P ++ [b]) := List.mem_append_left _ m
  have inQ : z ∈ nodes (a :: P) := List.mem_cons_of_mem _ m
  refine ⟨C.remain r d (a := b) (by simp) inP (back hb),?_⟩
  rintro (u|u)
  · exact (r inP).2 u
  exact Set.disjoint_left.mp front ha (H.remain l c inQ (by simp) u)

#print axioms remain
#print axioms trim
#print axioms radial_of_line

end Sheet
end GNRS.Round
