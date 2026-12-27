import Proofs.Combinatorics.GNRSEarDistrict

/-!
# Crosses at opposite ends cannot coexist

If two of their reserves meet, their union has a transverse subpath
alternating with every middle bar. If all reserves are disjoint,
both crosses and all middle bars are one crooked transaction.
-/

noncomputable section
namespace GNRS.Ear
open SimpleGraph Disc Set List

variable {V : Type*} {G : SimpleGraph V} {S D E P Q : Set V}
    {L I A J B : List V} {k : ℕ} {a b c d : V}
    {m : Ladder G S (nodes L) A B k}

/-- Connected reserves reaching opposite end intervals cannot meet. -/
lemma separate_ends (left : District G S L I (A ++ J ++ B) D m.tracks)
    (right : District G S L J (B ++ I ++ A) E m.tracks)
    (hk : 4 ≤ k) (absent : ¬ Crooked G S L.get k)
    (p : Thread G S (nodes L) a b P) (q : Thread G S (nodes L) c d Q)
    (u : P ⊆ D) (v : Q ⊆ E) : Disjoint P Q := by
  by_contra bad
  have conn := induce_union_connected p.conn.preconnected q.conn.preconnected
    (Set.not_disjoint_iff_nonempty_inter.mp bad)
  have rim : nodes L = nodes I ∪ nodes (A ++ J ++ B) :=
    (rotated_nodes left.order).trans nodes_append
  have ii : nodes I ⊆ nodes L := subset_union_left.trans rim.symm.subset
  have jj : nodes J ⊆ nodes L := by
    rw [rotated_nodes right.order,nodes_append]
    exact subset_union_left
  have off : Disjoint (nodes I) (nodes J) := left.off.mono left.inside
    (show nodes J ⊆ nodes (A ++ J ++ B) from
      fun _ z => List.mem_append_left _ (List.mem_append_right _ z))
  have cover : (P ∪ Q) ∩ nodes L ⊆ nodes I ∪ nodes J := by
    rintro z ⟨(h|h),r⟩
    · exact .inl (left.same ⟨u h,r⟩)
    exact .inr (right.same ⟨v h,r⟩)
  obtain ⟨x,xi,y,yj,W,w,t⟩ := thread_between (union_subset p.sub q.sub) conn
    ⟨a,.inl p.left,left.same ⟨u p.left,p.first⟩⟩
    ⟨c,.inr q.left,right.same ⟨v q.left,q.first⟩⟩ off ii jj cover
  have free : Disjoint W m.tracks :=
    (Set.disjoint_union_left.mpr ⟨left.free.mono_left u,right.free.mono_left v⟩).mono_left w
  have : Nonempty (Fin k) := ⟨⟨0,by omega⟩⟩
  have crook := crossing left.nd t m.x m.y m.bar m.path m.apart
    (fun i => free.mono_right (m.support i)) (middle_order left.order xi yj m)
  exact absent (crook.thin hk (by rw [Fintype.card_fin]; omega))

/-- Both crosses, with the middle bars between them, force a
crooked transaction of order k. -/
theorem one_clear (left : District G S L I (A ++ J ++ B) D m.tracks)
    (right : District G S L J (B ++ I ++ A) E m.tracks)
    (hk : 4 ≤ k) (absent : ¬ Crooked G S L.get k) :
    Clear G D I ∨ Clear G E J := by
  by_contra! bad
  obtain ⟨p⟩ := left.choose bad.1
  obtain ⟨q⟩ := right.choose bad.2
  have sep : Disjoint p.tracks q.tracks := by
    unfold Twin.tracks
    refine Set.disjoint_union_left.mpr ⟨Set.disjoint_union_right.mpr ⟨?_,?_⟩,
      Set.disjoint_union_right.mpr ⟨?_,?_⟩⟩
    · exact separate_ends left right hk absent p.first q.first p.left q.left
    · exact separate_ends left right hk absent p.first q.second p.left q.right
    · exact separate_ends left right hk absent p.second q.first p.right q.left
    exact separate_ends left right hk absent p.second q.second p.right q.right
  let Z := p.tracks ∪ q.tracks ∪ m.tracks
  have l : p.tracks ⊆ Z := fun _ h => .inl (.inl h)
  have r : q.tracks ⊆ Z := fun _ h => .inl (.inr h)
  let first := p.panel l (last_point left.order p.order q.position)
  let second := (q.panel r (last_point right.order q.order p.position)).flip
  let bars := m.panel (l p.point) (r q.point) (middle_order left.order p.position q.position m)
  have off : Disjoint (p.tracks ∪ q.tracks) m.tracks :=
    Set.disjoint_union_left.mpr ⟨left.free.mono_left p.sub,right.free.mono_left q.sub⟩
  have ne : p.c ≠ q.c := fun e => Set.disjoint_left.mp sep (e ▸ p.point) q.point
  have all := ((first.join second sep).join bars off).complete left.nd p.rim q.rim ne Subset.rfl
  exact absent (all.thin hk (by simp [Fintype.card_sum]))

#print axioms separate_ends
#print axioms one_clear
end GNRS.Ear
