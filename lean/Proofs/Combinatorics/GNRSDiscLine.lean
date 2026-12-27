import Proofs.Combinatorics.GNRSDiscOrder

/-!
# Cutting a simple path at a prescribed vertex

Use a list with no repetitions for the path in the disk split. We get
these lists from Mathlib's simple paths. Interior vertices can be
removed to obtain disjoint connected pieces and hence a bypass test.
-/

noncomputable section
namespace GNRS.Disc
open SimpleGraph Set List

variable {V : Type*} {G : SimpleGraph V} {S : Set V} {a c x y z : V}
  {L M P X Y : List V}

/-- A specified occurrence of y in a sublist lifts to an occurrence
with both its flanking sublists in the right places. -/
lemma marked (h : X ++ y :: Y <+ P) :
    ∃ l r, P = l ++ y :: r ∧ X <+ l ∧ Y <+ r := by
  induction P generalizing X with
  | nil => simp at h
  | cons a P ih =>
    rcases List.sublist_cons_iff.mp h with h | ⟨T,eq,t⟩
    · obtain ⟨l,r,e,s,u⟩ := ih h
      exact ⟨a :: l,r, by simp [e], s.cons _, u⟩
    cases X with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at eq
      obtain ⟨rfl,rfl⟩ := eq
      exact ⟨[],P,rfl,.refl _,t⟩
    | cons x X =>
      simp only [List.cons_append, List.cons.injEq] at eq
      obtain ⟨rfl,rfl⟩ := eq
      obtain ⟨l,r,e,s,u⟩ := ih t
      exact ⟨x :: l,r, by simp [e], s.cons_cons _, u⟩

lemma mark_middle (h : [x,y,z] <+ P) :
    ∃ l r, P = l ++ y :: r ∧ x ∈ l ∧ z ∈ r := by
  simpa only [List.singleton_sublist] using marked (X := [x]) (Y := [z]) h

lemma chain_connected (h : L.IsChain G.Adj) (ne : L ≠ []) :
    (G.induce (nodes L)).Connected := by
  induction L with
  | nil => contradiction
  | cons a L ih =>
    cases L with
    | nil => rw [show nodes [a] = {a} by ext; simp]; exact point G a
    | cons x L =>
      obtain ⟨e,t⟩ := List.isChain_cons_cons.mp h
      rw [nodes_cons]
      exact insert_connected (ih t (by simp)) (show x ∈ nodes (x :: L) by simp) e

/-- A simple path with named ends. -/
structure Line (G : SimpleGraph V) (a c : V) (P : List V) : Prop where
  first : ∃ T, P = a :: T
  last : ∃ T, P = T ++ [c]
  chain : P.IsChain G.Adj
  nd : P.Nodup

lemma Via.line (p : Via G S a c) : ∃ P, Line G a c P ∧ nodes P ⊆ S := by
  obtain ⟨A,sub,h,ha,hc⟩ := p
  let u : A := ⟨a,ha⟩
  let v : A := ⟨c,hc⟩
  obtain ⟨w,q⟩ := h.exists_isPath u v
  refine ⟨w.support.map Subtype.val, ⟨⟨w.support.tail.map Subtype.val, ?_⟩,
    ⟨w.support.dropLast.map Subtype.val, ?_⟩, ?_, ?_⟩, ?_⟩
  · exact congrArg (List.map Subtype.val) w.cons_tail_support.symm
  · rw [← List.map_singleton (f := Subtype.val) (a := v), ← List.map_append,
      w.dropLast_support_concat]
  · exact (List.isChain_map Subtype.val).mpr w.isChain_adj_support
  · exact (w.isPath_def.mp q).map Subtype.val_injective
  · intro x hx
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp (mem_nodes.mp hx)
    exact sub z.property

namespace Line

lemma start (p : Line G a c P) : a ∈ P := by
  obtain ⟨T,rfl⟩ := p.first
  simp

lemma finish (p : Line G a c P) : c ∈ P := by
  obtain ⟨T,rfl⟩ := p.last
  simp

lemma conn (p : Line G a c P) : (G.induce (nodes P)).Connected :=
  chain_connected p.chain (List.ne_nil_of_mem p.start)

lemma reverse (p : Line G a c P) : Line G c a P.reverse := by
  obtain ⟨l,e⟩ := p.first
  obtain ⟨r,f⟩ := p.last
  exact ⟨⟨r.reverse, by simp [f]⟩, ⟨l.reverse, by simp [e]⟩,
    List.isChain_reverse.mpr (p.chain.imp fun _ _ h => h.symm),
    List.nodup_reverse.mpr p.nd⟩

lemma start_left (p : Line G a c (L ++ M)) (h : L ≠ []) : a ∈ L := by
  obtain ⟨T,hT⟩ := p.first
  obtain ⟨_,rfl,_⟩ := (List.append_eq_cons_iff.mp hT).resolve_left (fun z => h z.1)
  simp

lemma finish_right (p : Line G a c (L ++ M)) (h : M ≠ []) : c ∈ M := by
  have r := p.reverse
  rw [List.reverse_append] at r
  exact List.mem_reverse.mp (r.start_left (by simpa using h))

/-- If x precedes y and z follows y, the two path portions certify
the reachability required for a bypass. -/
lemma pieces (p : Line G a c P) (h : [x,y,z] <+ P) :
    Via G (nodes P \ {y}) a x ∧ Via G (nodes P \ {y}) z c := by
  obtain ⟨l,r,rfl,xl,zr⟩ := mark_middle h
  have nl := List.ne_nil_of_mem xl
  have nr := List.ne_nil_of_mem zr
  have left := p.start_left nl
  have lc := chain_connected p.chain.left_of_append nl
  have nd := p.nd
  have off : y ∉ l := fun hy => nd.disjoint hy (List.mem_cons_self)
  have right : c ∈ r := by
    have q : Line G a c ((l ++ [y]) ++ r) := by simpa using p
    exact q.finish_right nr
  have rc := chain_connected p.chain.right_of_append.tail nr
  have off' := (List.nodup_cons.mp (nd.sublist (List.sublist_append_right ..))).1
  constructor
  · exact Via.along lc (fun w hw => ⟨List.mem_append.mpr (.inl hw),
      fun e => off ((show w = y from e) ▸ hw)⟩) left xl
  · exact Via.along rc (fun w hw => ⟨List.mem_append.mpr (.inr (List.mem_cons.mpr (.inr hw))),
      fun e => off' ((show w = y from e) ▸ hw)⟩) zr right

end Line

#print axioms marked
#print axioms mark_middle
#print axioms chain_connected
#print axioms Via.line
#print axioms Line.start
#print axioms Line.finish
#print axioms Line.conn
#print axioms Line.reverse
#print axioms Line.start_left
#print axioms Line.finish_right
#print axioms Line.pieces
end GNRS.Disc
