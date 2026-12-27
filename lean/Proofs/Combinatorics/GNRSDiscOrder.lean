import Proofs.Combinatorics.GNRSDiscLift

/-!
# Cyclic order of the prescribed vertices

The four-terminal test on a linear listing is invariant under rotation
and reversal. The ordered selection lemmas are used both to locate a
chord and to test three terminal arms of a tripod.
-/

noncomputable section
namespace GNRS.Disc
open SimpleGraph Set List

variable {V : Type*} {G : SimpleGraph V} {S A : Set V} {a b c d : V} {L M : List V}

@[simp] lemma nodes_nil : nodes ([] : List V) = ∅ := by ext; simp

@[simp] lemma nodes_cons : nodes (a :: L) = insert a (nodes L) := by ext; simp

@[simp] lemma nodes_append : nodes (L ++ M) = nodes L ∪ nodes M := by ext; simp

@[simp] lemma nodes_reverse : nodes L.reverse = nodes L := by ext; simp

lemma pair_or (ha : a ∈ L) (hb : b ∈ L) (ne : a ≠ b) :
    [a,b] <+ L ∨ [b,a] <+ L := by
  obtain ⟨l,r,rfl⟩ := List.append_of_mem ha
  rcases List.mem_append.mp hb with h | h
  · exact .inr ((List.singleton_sublist.mpr h).append
      (List.singleton_sublist.mpr (show a ∈ a :: r from List.mem_cons_self)))
  · have k : b ∈ r := (List.mem_cons.mp h).resolve_left ne.symm
    exact .inl (List.sublist_append_of_sublist_right
      ((List.singleton_sublist.mpr k).cons_cons a))

lemma split_four (h : [a,b,c,d] <+ L ++ M) :
    [a,b,c,d] <+ L ∨ ([a,b,c] <+ L ∧ d ∈ M) ∨ ([a,b] <+ L ∧ [c,d] <+ M) ∨
      (a ∈ L ∧ [b,c,d] <+ M) ∨ [a,b,c,d] <+ M := by
  obtain ⟨X,Y,e,hx,hy⟩ := List.sublist_append_iff.mp h
  simp only [List.cons_eq_append_iff, List.nil_eq_append_iff] at e
  rcases e with ⟨rfl,rfl⟩ | ⟨_,rfl,⟨rfl,rfl⟩ | ⟨_,rfl,⟨rfl,rfl⟩ |
    ⟨_,rfl,⟨rfl,rfl⟩ | ⟨_,rfl,rfl,rfl⟩⟩⟩⟩
  · exact .inr (.inr (.inr (.inr hy)))
  · exact .inr (.inr (.inr (.inl ⟨List.singleton_sublist.mp hx, hy⟩)))
  · exact .inr (.inr (.inl ⟨hx, hy⟩))
  · exact .inr (.inl ⟨hx, List.singleton_sublist.mp hy⟩)
  · exact .inl hx

lemma Pair.rotate (p : Pair G S a b c d) : Pair G S b c d a := by
  obtain ⟨A,B,s,t,h,k,m,x,y,z,w⟩ := p
  exact ⟨B,A,t,s,k,h,m.symm,z,w,y,x⟩

lemma Pair.reverse (p : Pair G S a b c d) : Pair G S d c b a := by
  obtain ⟨A,B,s,t,h,k,m,x,y,z,w⟩ := p
  exact ⟨B,A,t,s,k,h,m.symm,w,z,y,x⟩

lemma Clear.reverse (h : Clear G S L) : Clear G S L.reverse := by
  intro a b c d order p
  apply h _ p.reverse
  simpa using order.reverse

lemma Clear.rotate (h : Clear G S (L ++ M)) : Clear G S (M ++ L) := by
  intro a b c d order p
  rcases split_four order with o | ⟨s,t⟩ | ⟨s,t⟩ | ⟨s,t⟩ | o
  · exact h (List.sublist_append_of_sublist_right o) p
  · exact h ((List.singleton_sublist.mpr t).append s) p.rotate.rotate.rotate
  · exact h (t.append s) p.rotate.rotate
  · exact h (t.append (List.singleton_sublist.mpr s)) p.rotate
  · exact h (List.sublist_append_of_sublist_left o) p

/-- Filter a list down to exactly the specified set of entries. -/
lemma select_nodes (sub : A ⊆ nodes L) :
    ∃ X, X <+ L ∧ nodes X = A ∧ A.ncard ≤ X.length := by
  classical
  let X := L.filter fun x => decide (x ∈ A)
  have eq : nodes X = A := by
    ext x
    simp only [mem_nodes, X, List.mem_filter, decide_eq_true_eq]
    exact ⟨And.right, fun hx => ⟨sub hx, hx⟩⟩
  refine ⟨X, List.filter_sublist, eq, ?_⟩
  have cs : (X.toFinset : Set V) = A := by ext; simp [← eq]
  rw [← cs, ncard_coe_finset]
  exact List.toFinset_card_le X

lemma ordered_three (sub : A ⊆ nodes L) (size : 2 < A.ncard) :
    ∃ a b c, [a,b,c] <+ L ∧ a ∈ A ∧ b ∈ A ∧ c ∈ A := by
  obtain ⟨X, s, e, le⟩ := select_nodes sub
  match X with
  | [] | [_] | [_,_] => simp only [List.length_nil, List.length_cons] at le; omega
  | a :: b :: c :: X =>
    refine ⟨a,b,c, (show [a,b,c] <+ a :: b :: c :: X by simp).trans s, ?_⟩
    simp [← e]

lemma ordered_four (sub : A ⊆ nodes L) (size : 3 < A.ncard) :
    ∃ a b c d, [a,b,c,d] <+ L ∧ a ∈ A ∧ b ∈ A ∧ c ∈ A ∧ d ∈ A := by
  obtain ⟨X, s, e, le⟩ := select_nodes sub
  match X with
  | [] | [_] | [_,_] | [_,_,_] => simp only [List.length_nil, List.length_cons] at le; omega
  | a :: b :: c :: d :: X =>
    refine ⟨a,b,c,d, (show [a,b,c,d] <+ a :: b :: c :: d :: X by simp).trans s, ?_⟩
    simp [← e]

#print axioms nodes_nil
#print axioms nodes_cons
#print axioms nodes_append
#print axioms nodes_reverse
#print axioms pair_or
#print axioms split_four
#print axioms Pair.rotate
#print axioms Pair.reverse
#print axioms Clear.reverse
#print axioms Clear.rotate
#print axioms select_nodes
#print axioms ordered_three
#print axioms ordered_four
end GNRS.Disc
