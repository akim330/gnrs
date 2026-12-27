import Proofs.Combinatorics.GNRSDiscCover

/-!
# Gluing polygonal disks along their common path

The directed edges and faces add disjointly. The two vertex counts
overlap by the number of path vertices, which cancels against the two
copies of the path in the rim lengths. We thereby obtain the disk
Euler identity and the explicit polygonal embedding.
-/

noncomputable section
namespace GNRS.Disc
open SimpleGraph Set List

variable {V : Type*} {G : SimpleGraph V} {S : Set V} {a c : V}
  {P O W L M : List V} {F K : Set (List V)}

lemma Patch.rotate (p : Patch G S L F) (e : L ~r M) : Patch G S M F := by
  refine ⟨p.toFaces,e.nodup_iff.mp p.nd,p.long.trans_eq e.perm.length_eq,
    by rw [← rotated_nodes e]; exact p.inside,
    by rw [← rotated_nodes e]; exact p.access, ?_,by rw [← e.perm.length_eq]; exact p.euler⟩
  exact fun x y => (p.uses x y).trans ⟨fun u => u.rotate e,fun u => u.rotate e.symm⟩

lemma Slice.access (h : Slice G S a c W O P) : Access G S (nodes (a :: (W ++ c :: O))) := by
  intro x hx
  by_cases k : x ∈ nodes P
  · exact ⟨a,by simp,Via.along h.chord.conn (h.path.trans sdiff_subset) k h.chord.start⟩
  obtain ⟨t,h,tpath⟩ := h.cover x ⟨hx,k⟩
  refine ⟨t,?_,tpath.mono sdiff_subset⟩
  rcases h with w|o
  · simp [mem_nodes.mp w]
  · simp [mem_nodes.mp o]

variable [Finite V]

lemma Slice.count (h : Slice G S a c W O P)
    (p : Patch G (region G S P O) (P ++ O) F)
    (q : Patch G (region G S P W) (P.reverse ++ W) K) :
    2 * S.ncard + 2 * (F ∪ K).ncard =
      (darts (F ∪ K)).ncard + (a :: (W ++ c :: O)).length + 2 := by
  have v := ncard_union_add_ncard_inter (region G S P O) (region G S P W)
  rw [h.region_union,h.inter,nodes_ncard h.chord.nd] at v
  have e := h.different p q
  rw [ncard_union_eq (p.toFaces.separate e) p.finite q.finite,
    darts_union,ncard_union_eq e]
  have l := p.euler
  have r := q.euler
  simp only [List.length_append,List.length_cons,List.length_reverse] at l r ⊢
  omega

/-- Direct gluing on the stable splitting path. -/
theorem Slice.glue (h : Slice G S a c W O P)
    (p : Patch G (region G S P O) (P ++ O) F)
    (q : Patch G (region G S P W) (P.reverse ++ W) K) :
    Patch G S (a :: (W ++ c :: O)) (F ∪ K) := by
  refine ⟨p.toFaces.union q.toFaces (h.different p q) (h.share p q),
    h.frame.nd,h.old_long,h.frame.inside,h.access,?_,h.count p q⟩
  intro x y
  rw [uses_union,p.uses,q.uses,h.arrows]

/-- The certificate is realized as a finite collection of actual
oriented face lists. -/
theorem Cuts.patch (d : Cuts G S L) (long : 3 ≤ L.length) : ∃ F, Patch G S L F := by
  induction d with
  | polygon nd p => exact ⟨_,p.patch nd long⟩
  | split e h _ _ ih ik =>
    obtain ⟨F,p⟩ := ih h.long
    obtain ⟨K,q⟩ := ik h.flip.long
    exact ⟨F ∪ K, (h.glue p q).rotate e.symm⟩

#print axioms Patch.rotate
#print axioms Slice.access
#print axioms Slice.count
#print axioms Slice.glue
#print axioms Cuts.patch
end GNRS.Disc
