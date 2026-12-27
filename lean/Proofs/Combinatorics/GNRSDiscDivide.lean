import Proofs.Combinatorics.GNRSDiscTrim

/-!
# Two arms along a path

For two marked vertices we can route them out to the two old ends.
For three marked vertices, delete the middle vertex. The two pieces
remaining are disjoint terminal arms touching the deleted point.
-/

noncomputable section
namespace GNRS.Disc
open SimpleGraph Set List

variable {V : Type*} {G : SimpleGraph V} {S A B : Set V} {a c x y z : V}
  {L P : List V}

/-- Two disjoint pieces of a path, joining a and c to x and z. -/
structure Pieces (G : SimpleGraph V) (S : Set V) (a c x z : V) (A B : Set V) : Prop where
  left : A ⊆ S
  right : B ⊆ S
  ca : (G.induce A).Connected
  cb : (G.induce B).Connected
  apart : Disjoint A B
  la : a ∈ A
  lx : x ∈ A
  rc : c ∈ B
  rz : z ∈ B

lemma Line.pair (p : Line G a c P) (h : [x,z] <+ P) :
    ∃ A B, Pieces G (nodes P) a c x z A B := by
  obtain ⟨l,r,rfl,lo,_⟩ := marked (X := [x]) (y := z) (Y := []) h
  have xl := List.singleton_sublist.mp lo
  have nl := List.ne_nil_of_mem xl
  have nr : z :: r ≠ [] := by simp
  refine ⟨nodes l, nodes (z :: r), ?_, ?_, chain_connected p.chain.left_of_append nl,
    chain_connected p.chain.right_of_append nr, ?_, p.start_left nl, xl, p.finish_right nr,
    List.mem_cons_self⟩
  · rw [nodes_append]; exact Set.subset_union_left
  · rw [nodes_append]; exact Set.subset_union_right
  · exact Set.disjoint_left.mpr fun _ v w => p.nd.disjoint v w

lemma Line.three (p : Line G a c P) (h : [x,y,z] <+ P) :
    ∃ A B, Pieces G (nodes P \ {y}) a c x z A B ∧ Touch G {y} A ∧ Touch G {y} B := by
  obtain ⟨l,r,rfl,xl,zr⟩ := mark_middle h
  have nl := List.ne_nil_of_mem xl
  have nr := List.ne_nil_of_mem zr
  have off : y ∉ l := fun hy => p.nd.disjoint hy (List.mem_cons_self)
  have off' := (List.nodup_cons.mp (p.nd.sublist (List.sublist_append_right ..))).1
  have q : Line G a c ((l ++ [y]) ++ r) := by simpa using p
  have left := p.chain.rel_getLast_head_of_append nl (by simp)
  have right := p.chain.right_of_append
  have right' : G.Adj y (r.head nr) := by
    cases r with
    | nil => contradiction
    | cons u t => exact (List.isChain_cons_cons.mp right).1
  refine ⟨nodes l, nodes r, ⟨?_, ?_, chain_connected p.chain.left_of_append nl,
    chain_connected q.chain.right_of_append nr, ?_, p.start_left nl, xl,
    q.finish_right nr, zr⟩,
    ⟨y,rfl,_,List.getLast_mem nl,left.symm⟩, y,rfl,_,List.head_mem nr,right'⟩
  · exact fun w hw => ⟨List.mem_append.mpr (.inl hw),
      fun e => off ((show w = y from e) ▸ hw)⟩
  · exact fun w hw => ⟨List.mem_append.mpr (.inr (List.mem_cons.mpr (.inr hw))),
      fun e => off' ((show w = y from e) ▸ hw)⟩
  · exact Set.disjoint_left.mpr fun _ v w => p.nd.disjoint v (List.mem_cons.mpr (.inr w))

#print axioms Line.pair
#print axioms Line.three
end GNRS.Disc
