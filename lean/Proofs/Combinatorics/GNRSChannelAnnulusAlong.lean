import Proofs.Combinatorics.GNRSDiscLine

/-!
# Specified subpaths and joins of simple paths

Keep the lists themselves, so that interior portions can be
recovered after many joins. The degenerate one-point case matters
on wheel blocks where both incident radial paths use the same gate.
-/

namespace GNRS.Disc
open SimpleGraph Set List

variable {V : Type*} {G : SimpleGraph V} {x y z : V} {P Q L : List V}

theorem Line.point (G : SimpleGraph V) (x : V) : Line G x x [x] :=
  ⟨⟨[],rfl⟩,⟨[],rfl⟩,.singleton _, by simp⟩

/-- Add a path with its last point removed to a path starting there. -/
theorem Line.prepend {A : List V} (p : Line G x y (A ++ [y])) (q : Line G y z Q)
    (touch : ∀ a ∈ A ++ [y], a ∈ Q → a = y) : Line G x z (A ++ Q) := by
  obtain ⟨B,rfl⟩ := q.first
  have neat : (A ++ y :: B).Nodup := by
    rw [show A ++ y :: B = (A ++ [y]) ++ B by simp]
    refine List.nodup_append'.mpr ⟨p.nd,q.nd.of_cons,fun a ha hb => ?_⟩
    obtain rfl := touch a ha (List.mem_cons_of_mem _ hb)
    exact (List.nodup_cons.mp q.nd).1 hb
  refine ⟨?_,?_,List.isChain_split.mpr ⟨p.chain,q.chain⟩,neat⟩
  · obtain ⟨T,e⟩ := p.first
    exact ⟨T ++ B,by rw [show A ++ y :: B = (A ++ [y]) ++ B by simp,e]; rfl⟩
  · obtain ⟨T,e⟩ := q.last
    exact ⟨A ++ T,by rw [e,List.append_assoc]⟩

/-- Add all but the first point of a second path. -/
theorem Line.extend {B : List V} (p : Line G x y P) (q : Line G y z (y :: B))
    (touch : ∀ a ∈ P, a ∈ y :: B → a = y) : Line G x z (P ++ B) := by
  obtain ⟨A,rfl⟩ := p.last
  simpa using p.prepend q touch

/-- Concatenate two paths at their only common vertex. -/
theorem Line.join (p : Line G x y P) (q : Line G y z Q)
    (touch : ∀ a ∈ P, a ∈ Q → a = y) :
    ∃ L, Line G x z L ∧ P <+: L ∧ Q <:+ L ∧ nodes L = nodes P ∪ nodes Q := by
  obtain ⟨A,rfl⟩ := p.last
  obtain ⟨B,rfl⟩ := q.first
  refine ⟨A ++ y :: B,p.prepend q touch,⟨B,by simp⟩,⟨A,rfl⟩,?_⟩
  ext a
  simp only [mem_nodes,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,Set.mem_union]
  tauto

private theorem piece (A B C : List V) (h : (A ++ x :: (B ++ y :: C)).IsChain G.Adj)
    (n : (A ++ x :: (B ++ y :: C)).Nodup) :
    ∃ Q, Line G x y Q ∧ Q <:+: A ++ x :: (B ++ y :: C) := by
  have e : x :: (B ++ y :: C) = (x :: B ++ [y]) ++ C := by simp
  have k := h.right_of_append
  rw [e] at k
  have no := (List.nodup_append'.mp n).2.1
  rw [e] at no
  exact ⟨x :: B ++ [y],⟨⟨_,rfl⟩,⟨x :: B,rfl⟩,k.left_of_append,
    (List.nodup_append'.mp no).1⟩,A,C,by simp⟩

/-- Retain exactly the interval between any two vertices on a simple
chain. Its direction may differ from the direction of the given list. -/
theorem interval (h : P.IsChain G.Adj) (n : P.Nodup) (hx : x ∈ P) (hy : y ∈ P) :
    ∃ Q, Line G x y Q ∧ (Q <:+: P ∨ Q.reverse <:+: P) := by
  obtain ⟨A,B,rfl⟩ := List.append_of_mem hx
  rcases List.mem_append.mp hy with u|v
  · obtain ⟨C,D,rfl⟩ := List.append_of_mem u
    rw [List.append_assoc,List.cons_append] at h n ⊢
    obtain ⟨Q,q,s⟩ := piece C D B h n
    exact ⟨Q.reverse,q.reverse,.inr (by rwa [List.reverse_reverse])⟩
  rcases List.mem_cons.mp v with rfl|u
  · exact ⟨[y],Line.point G _,.inl ⟨A,B,by simp⟩⟩
  obtain ⟨C,D,rfl⟩ := List.append_of_mem u
  obtain ⟨Q,q,s⟩ := piece A C D h n
  exact ⟨Q,q,.inl s⟩

#print axioms Line.point
#print axioms Line.prepend
#print axioms Line.extend
#print axioms Line.join
#print axioms interval

end GNRS.Disc
