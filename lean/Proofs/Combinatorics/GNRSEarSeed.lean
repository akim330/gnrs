import Proofs.Combinatorics.GNRSEarSector

/-!
# Locating the chord and its spanning buffers

The second bar, directed from its right end to its left end,
surrounds at least one contact of the first bar. Each later bar
connects the two flanks of the resulting interval.
-/

noncomputable section
namespace GNRS.Ear
open SimpleGraph Disc Set List

variable {V I J : Type*} {G : SimpleGraph V} {S D X : Set V}
    {L A B : List V} {w : Arcs V} {T : I → Set V} {r k : ℕ} {B' : J → Set V}

/-- Choice of the initial chord and buffers before the local graph
is compressed. The bar used for the chord is traversed in reverse. -/
structure Candidate (G : SimpleGraph V) (S : Set V) (L : List V) (w : Arcs V)
    (X : Set V) (T : I → Set V) : Prop where
  inner : w.W ≠ []
  path : Thread G S (nodes L) w.a w.c X
  buffers : Buffers G T
  spans : w.Spans T
  apart : ∀ i j, i ≠ j → Disjoint (T i) (T j)
  off : ∀ i, Disjoint X (T i)

theorem Ladder.prepare (s : Ladder G S (nodes L) A B (r+2))
    (na : A.Nodup) (nb : B.Nodup) (O Y : List V) :
    ∃ (w : Arcs V) (X : Set V) (T : Fin r → Set V),
      w.O = O ∧ w.Y = Y ∧ w.core = B ++ A ∧ X ⊆ s.tracks ∧
      (∀ i, T i ⊆ s.tracks) ∧ Candidate G S L w X T := by
  let i : Fin (r+2) := ⟨1,by omega⟩
  let j : Fin (r+2) := ⟨0,by omega⟩
  let e : Fin r → Fin (r+2) := fun t => ⟨t.val+2,by omega⟩
  obtain ⟨U,V',ae⟩ := List.append_of_mem (s.left i)
  obtain ⟨W,Z,be⟩ := List.append_of_mem (s.right i)
  let w : Arcs V := ⟨s.y i,s.x i,Z ++ U,W,V',O,Y⟩
  have ji : j < i := by exact Nat.zero_lt_one
  have m : s.x j ∈ U := before_split (ae ▸ na) (ae ▸ s.asc j i ji)
  have later (t) : i < e t := by simp [i,e,Fin.lt_def]
  refine ⟨w,s.bar i,fun t => s.bar (e t),rfl,rfl,?_,s.support i,
    fun t => s.support (e t),?_,(s.path i).symm,fun _ => (s.path _).conn,?_,?_,?_⟩
  · exact (show w.core = (W ++ s.y i :: Z) ++ (U ++ s.x i :: V') by
      simp [w,Arcs.core,Arcs.center,Arcs.middle,List.append_assoc]).trans
        (congrArg₂ List.append be.symm ae.symm)
  · exact List.ne_nil_of_mem (List.mem_append_right Z m)
  · intro t
    have a : s.x (e t) ∈ V' := after_split (ae ▸ na) (ae ▸ s.asc _ _ (later t))
    have b : s.y (e t) ∈ W := before_split (be ▸ nb) (be ▸ s.desc _ _ (later t))
    exact ⟨⟨_,(s.path _).right,b⟩,⟨_,(s.path _).left,a⟩⟩
  · intro u v ne
    exact s.apart _ _ (fun eq => ne (by simpa [e,Fin.ext_iff] using eq))
  exact fun t => s.apart _ _ (later t).ne

lemma Candidate.seed (h : Candidate G S L w X T) (f : Fence G S L w D B')
    (old : nodes w.Y ⊆ nodes w.O) (sub : X ⊆ D \ ⋃ i, B' i)
    (near : ∀ i, T i ⊆ D \ ⋃ j, B' j) :
    Seed G w (D \ ⋃ i, B' i) X T := by
  refine ⟨sub,h.path.conn,h.path.left,h.path.right,?_,h.buffers,h.spans,near,h.apart,h.off⟩
  have all : nodes (w.rim w.Y) ⊆ nodes L := by
    rw [rotated_nodes f.old,w.rim_nodes,w.rim_nodes]
    exact Set.union_subset_union Subset.rfl old
  have n := f.distinct
  rw [Arcs.rim,List.nodup_cons,List.nodup_append'] at n
  rw [Set.disjoint_left]
  intro z hz m
  have k : z ∈ w.W ++ w.c :: w.band w.Y := List.mem_append.mpr
    (m.imp_right (fun v => List.mem_cons_of_mem _ v))
  have b : z ∈ nodes L := all (List.mem_cons_of_mem _ k)
  rcases h.path.ends _ hz b with rfl|rfl
  · exact n.1 k
  rcases m with l|r
  · exact n.2.2.2 l List.mem_cons_self
  exact (List.nodup_cons.mp n.2.2.1).1 r

#print axioms Candidate
#print axioms Ladder.prepare
#print axioms Candidate.seed
end GNRS.Ear
