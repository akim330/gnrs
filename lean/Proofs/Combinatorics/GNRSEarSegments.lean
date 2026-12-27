import Proofs.Combinatorics.GNRSEarExact

/-!
# Retained and discarded segments of a route

A rerouting may keep one end of a path or both ends separately.
In either case the discarded segment, with the attachment vertices
included, overlaps each retained piece at only one vertex. Pruning
inside the segment therefore preserves the pieces that are kept.
-/

noncomputable section
namespace GNRS.Ear
open SimpleGraph Disc List Set

variable {V : Type*} {G : SimpleGraph V} {A D : Set V} {a b x y : V}
  {P : List V}

/-- Retain the path from a to x, leaving a single contact with D. -/
structure Segment (G : SimpleGraph V) (A D : Set V) (a x : V) (K : Set V) : Prop where
  sub : K ⊆ A
  conn : (G.induce K).Connected
  start : a ∈ K
  contact : x ∈ K
  small : (K ∩ D).Subsingleton

lemma single_cut (p : Line G a b P) (hx : x ∈ P) :
    ∃ K D, Segment G (nodes P) D a x K ∧ D ⊆ nodes P ∧
      (G.induce D).Connected ∧ x ∈ D ∧ b ∈ D := by
  obtain ⟨l,r,rfl⟩ := List.append_of_mem hx
  have q : Line G a b ((l ++ [x]) ++ r) := by simpa using p
  have nd := p.nd
  have one : nodes (l ++ [x]) ∩ nodes (x :: r) ⊆ {x} := by
    rintro u ⟨hu,ku⟩
    rcases List.mem_append.mp hu with h | h
    · exact (nd.disjoint h ku).elim
    · exact List.mem_singleton.mp h
  have sub : nodes (l ++ [x]) ⊆ nodes (l ++ x :: r) := by
    intro v hv
    rcases List.mem_append.mp hv with h|h
    · exact List.mem_append.mpr (.inl h)
    · exact List.mem_append.mpr (.inr (List.mem_cons.mpr (.inl (List.mem_singleton.mp h))))
  refine ⟨nodes (l ++ [x]),nodes (x :: r),⟨sub,
    chain_connected q.chain.left_of_append (by simp),q.start_left (by simp),
    by simp,Set.subsingleton_singleton.anti one⟩,?_,
    chain_connected p.chain.right_of_append (by simp),by simp,p.finish_right (by simp)⟩
  exact fun _ h => List.mem_append.mpr (.inr h)

/-- Cut at the first contact x, then cut the remaining suffix at y.
The order along the old path determines which endpoint is retained
by each new route. -/
lemma double_cut (p : Line G a b P) (order : [x,y] <+ P) :
    ∃ K J D, Segment G (nodes P) D a x K ∧ Segment G (nodes P) D b y J ∧
      Disjoint K J ∧ D ⊆ nodes P ∧ (G.induce D).Connected ∧ x ∈ D ∧ y ∈ D := by
  obtain ⟨l,t,rfl,_,s⟩ := marked (X := []) (y := x) (Y := [y]) order
  obtain ⟨m,r,rfl⟩ := List.append_of_mem (List.singleton_sublist.mp s)
  let K := l ++ [x]
  let J := y :: r
  let D := x :: (m ++ [y])
  let P := l ++ x :: (m ++ y :: r)
  have eq : P = K ++ (m ++ J) := by simp [P,K,J]
  have eq' : P = l ++ (D ++ r) := by simp [P,D]
  have q : Line G a b (K ++ (m ++ J)) := by simpa [K,J] using p
  have v : Line G a b (l ++ (D ++ r)) := by simpa [D] using p
  have ka := q.start_left (by simp [K])
  have jb : b ∈ J := by
    have w : Line G a b ((K ++ m) ++ J) := by simpa using q
    exact w.finish_right (by simp [J])
  have sk : nodes K ⊆ nodes P := by
    rw [eq]; exact fun _ h => List.mem_append.mpr (.inl h)
  have sj : nodes J ⊆ nodes P := by
    rw [eq]; exact fun _ h => List.mem_append.mpr (.inr (List.mem_append.mpr (.inr h)))
  have sd : nodes D ⊆ nodes P := by
    rw [eq',nodes_append,nodes_append]
    exact fun _ h => .inr (.inl h)
  have one : nodes K ∩ nodes D ⊆ {x} := by
    rintro u ⟨hu,du⟩
    rcases List.mem_append.mp hu with h|h
    · exact (v.nd.disjoint h (List.mem_append.mpr (.inl du))).elim
    · exact List.mem_singleton.mp h
  have two : nodes J ∩ nodes D ⊆ {y} := by
    rintro u ⟨hu,du⟩
    rcases List.mem_cons.mp hu with h|h
    · exact h
    have t := (v.nd.sublist (List.sublist_append_right ..)).disjoint
    exact (t du h).elim
  have sep : Disjoint (nodes K) (nodes J) :=
    Set.disjoint_left.mpr fun _ k j => q.nd.disjoint k (List.mem_append.mpr (.inr j))
  refine ⟨nodes K,nodes J,nodes D,
    ⟨sk,chain_connected q.chain.left_of_append (by simp [K]),ka,
      by simp [K],Set.subsingleton_singleton.anti one⟩,
    ⟨sj,chain_connected q.chain.right_of_append.right_of_append (by simp [J]),jb,
      by simp [J],Set.subsingleton_singleton.anti two⟩,
    sep,sd,chain_connected v.chain.right_of_append.left_of_append (by simp [D]),
    by simp [D],by simp [D]⟩

#print axioms Segment
#print axioms single_cut
#print axioms double_cut
end GNRS.Ear
