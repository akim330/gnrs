import Proofs.Combinatorics.GNRSEarPattern

/-!
# A transverse path through nested rim intervals

One path alternating with every member of a nonempty disjoint family
certifies a crooked transaction. The two cuts precede the ends of
the transverse path. Each of the other paths is a witness for both
of its open arcs, and conversely.
-/

noncomputable section
namespace GNRS.Ear
open SimpleGraph Disc Set List

variable {V I : Type*} {G : SimpleGraph V} {S D : Set V} {L : List V}
    {u v : V} {k n : ℕ} {f : Fin n → V}

lemma Crooked.thin {m : ℕ} (h : Crooked G S f m) (hk : 4 ≤ k) (size : k ≤ m) :
    Crooked G S f k := by
  obtain ⟨M,U,c,card,r⟩ := h
  obtain ⟨N,sub,count,b⟩ := c.thin hk (size.trans_eq card.symm)
  exact ⟨N,U,b,count,r.mono sub⟩

theorem crossing [Fintype I] [Nonempty I] (nd : L.Nodup)
    (special : Thread G S (nodes L) u v D) (a b : I → V) (T : I → Set V)
    (path : ∀ i, Thread G S (nodes L) (a i) (b i) (T i))
    (apart : ∀ i j, i ≠ j → Disjoint (T i) (T j))
    (off : ∀ i, Disjoint D (T i))
    (ord : ∀ i, Subcycle [u,a i,v,b i] L) :
    Crooked G S L.get (Fintype.card I + 1) := by
  let A : Option I → V := fun o => o.elim u a
  let B : Option I → V := fun o => o.elim v b
  let U : Option I → Set V := fun o => o.elim D T
  let W := ⋃ i, U i
  have d : D ⊆ W := Set.subset_iUnion U none
  have t (i) : T i ⊆ W := Set.subset_iUnion U (some i)
  obtain ⟨i⟩ := ‹Nonempty I›
  rw [← Fintype.card_option]
  apply pattern nd special.first special.last special.ne A B U
  · rintro (_|j)
    · exact special
    exact path j
  · rintro (_|j) (_|l) ne
    · exact (ne rfl).elim
    · exact off l
    · exact (off j).symm
    exact apart j l (fun e => ne (congrArg some e))
  · rintro (_|j)
    · exact .inl rfl
    exact .inr (ord j).front
  · rintro (_|j)
    · exact .inl rfl
    exact .inr (ord j).turn.turn.front
  · rintro (_|j)
    · exact ⟨_,t i (path i).left,(ord i).front⟩
    exact ⟨_,d special.right,(ord j).turn.front⟩
  rintro (_|j)
  · exact ⟨_,t i (path i).right,(ord i).turn.turn.front⟩
  exact ⟨_,d special.left,(ord j).turn.turn.turn.front⟩

#print axioms Crooked.thin
#print axioms crossing
end GNRS.Ear
