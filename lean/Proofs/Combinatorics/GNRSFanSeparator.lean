import Proofs.Combinatorics.GNRSFanChoice

/-!
# KTW's separation lemma

Lemma `sep1-2` in `secSpaths.tex`, Kawarabayashi, Thomas and Wollan,
arXiv:2010.12397. At a largest rooted side of order at most k, every
unused unit of capacity would let us include one more neighbor. Thus
a cut smaller than k consists of targets. Menger in the far side
gives disjoint paths from all cut vertices simultaneously.
-/

namespace GNRS.Fan
open Set SimpleGraph Disc
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {X Y A B : Set V} {k : ℕ}

namespace Optimal

/-- If a cut vertex is not itself a target, some neighbor must be
strictly across the cut. Otherwise that vertex can leave B entirely. -/
lemma neighbor [Fintype V] (h : Optimal G X Y k A B)
    {x : V} (hx : x ∈ A ∩ B) (miss : x ∉ Y) : ∃ y ∈ B \ A, G.Adj x y := by
  by_contra none
  have sep : Grid.Separation G A (B \ {x}) := by
    constructor
    · apply eq_univ_of_forall
      intro v
      by_cases ha : v ∈ A
      · exact .inl ha
      have cov : v ∈ A ∪ B := h.sep.cover.symm ▸ mem_univ v
      exact .inr ⟨cov.resolve_left ha,fun e => ha ((show v = x from e).symm ▸ hx.1)⟩
    · intro a ha b hb e
      have far : b ∈ B \ A := ⟨hb.1.1,hb.2⟩
      by_cases eq : a = x
      · exact none ⟨b,far,eq ▸ e⟩
      exact h.sep.apart a ⟨ha.1,fun ab => ha.2 ⟨ab,eq⟩⟩ b far e
  have right : Y ⊆ B \ {x} :=
    fun _ hy => ⟨h.right hy,fun eq => miss ((show _ = x from eq) ▸ hy)⟩
  have lt : (A ∩ (B \ {x})).ncard < (A ∩ B).ncard := by
    rw [← inter_sdiff_assoc]
    exact ncard_sdiff_singleton_lt_of_mem hx
  exact lt.not_ge (h.compare sep Subset.rfl right (lt.le.trans h.size))

/-- With room for one more cut vertex, a neighbor on the open
far side would contradict maximality of A. -/
lemma small [Fintype V] (h : Optimal G X Y k A B) (lt : (A ∩ B).ncard < k) :
    A ∩ B ⊆ Y := by
  intro x hx
  by_contra miss
  obtain ⟨y,hy,e⟩ := h.neighbor hx miss
  have inc := subset_insert y A
  have grow : Candidate G X Y k (insert y A) B := by
    refine ⟨⟨?_,?_⟩,h.left.trans inc,h.right,?_,?_⟩
    · rw [insert_union, h.sep.cover, insert_eq_of_mem (mem_univ y)]
    · intro a ha b hb
      have old := ha.1.resolve_left (fun eq => ha.2 (eq.symm ▸ hy.1))
      exact h.sep.apart a ⟨old,ha.2⟩ b ⟨hb.1,fun z => hb.2 (inc z)⟩
    · rw [insert_inter_of_mem hy.1]
      exact (ncard_insert_le _ _).trans lt
    · rintro v (rfl | hv)
      · obtain ⟨u,hu,p⟩ := h.root x hx.1
        exact ⟨u,hu,(p.mono inc).step (mem_insert _ _) e⟩
      obtain ⟨u,hu,p⟩ := h.root v hv
      exact ⟨u,hu,p.mono inc⟩
  exact hy.2 ((h.best _ _ grow inc).1.symm.subset (mem_insert _ _))

/-- Glue a separation of G[B] onto the near side. The old cut lies
entirely in the first of the two new parts. Thus the glued cut is
exactly the image of the cut in the induced graph. -/
lemma glue (h : Optimal G X Y k A B) {C D : Set B}
    (s : Grid.Separation (G.induce B) C D) (left : Subtype.val ⁻¹' (A ∩ B) ⊆ C) :
    Grid.Separation G (A ∪ Subtype.val '' C) (Subtype.val '' D) ∧
      (A ∪ Subtype.val '' C) ∩ (Subtype.val '' D) = Subtype.val '' (C ∩ D) := by
  have first (u : B) : u.val ∈ A ∪ Subtype.val '' C ↔ u ∈ C := by
    refine ⟨?_,fun m => .inr ⟨u,m,rfl⟩⟩
    rintro (a | ⟨v,hv,e⟩)
    · exact left ⟨a,u.property⟩
    exact Subtype.ext e ▸ hv
  refine ⟨⟨?_,?_⟩,?_⟩
  · apply eq_univ_of_forall
    intro v
    rcases (show v ∈ A ∪ B from h.sep.cover.symm ▸ mem_univ v) with va | vb
    · exact .inl (.inl va)
    let u : B := ⟨v,vb⟩
    have cov : u ∈ C ∪ D := s.cover.symm ▸ mem_univ u
    exact cov.imp (first u).mpr (fun hd => ⟨u,hd,rfl⟩)
  · rintro a ha _ ⟨⟨v,hv,rfl⟩,nb⟩ e
    by_cases ab : a ∈ B
    · let u : B := ⟨a,ab⟩
      exact s.apart u ⟨(first u).mp ha.1,fun d => ha.2 ⟨u,d,rfl⟩⟩
        v ⟨hv,fun c => nb ((first v).mpr c)⟩ e
    have aa := ha.1.resolve_right (by rintro ⟨u,_,rfl⟩; exact ab u.property)
    exact h.sep.apart a ⟨aa,ab⟩ v ⟨v.property,fun va => nb (.inl va)⟩ e
  · ext v
    constructor
    · rintro ⟨ha,⟨u,hu,rfl⟩⟩
      exact ⟨u,⟨(first u).mp ha,hu⟩,rfl⟩
    rintro ⟨u,hu,rfl⟩
    exact ⟨(first u).mpr hu.1,⟨u,hu.2,rfl⟩⟩

/-- A smaller cut in B would extend the near side while reducing the
order. The comparison lemma handles disconnected extra components. -/
lemma linked [Fintype V] (h : Optimal G X Y k A B) : Inside G B (A ∩ B) Y (A ∩ B).ncard := by
  apply Grid.menger
  intro C D s left right
  obtain ⟨sep,eq⟩ := h.glue s left
  have far : Y ⊆ Subtype.val '' D := fun y hy => ⟨⟨y,h.right hy⟩,right hy,rfl⟩
  have count := congrArg Set.ncard eq
  rw [ncard_image_of_injective _ Subtype.val_injective] at count
  by_contra! bad
  exact bad.not_ge ((h.compare sep subset_union_left far
    (count.le.trans (bad.le.trans h.size))).trans_eq count)

end Optimal

/-- The version used in Step 15. All vertices of the near side are
rooted, and the far side has a linkage of the full cut order even
in the small-cut case. -/
theorem sep1_2_rooted [Fintype V] (no : ¬ Grid.Linkage G X Y (k+1)) :
    ∃ A B, Candidate G X Y k A B ∧ Inside G B (A ∩ B) Y (A ∩ B).ncard ∧
      ((A ∩ B).ncard = k ∨ (A ∩ B).ncard < k ∧ A ∩ B ⊆ Y) := by
  obtain ⟨A,B,h⟩ := choose_cut no
  refine ⟨A,B,h.toCandidate,h.linked,?_⟩
  exact h.size.eq_or_lt.imp_right fun lt => ⟨lt,h.small lt⟩

/-- KTW `sep1-2`. The two alternatives are exclusive by their orders.
The proof also allows empty terminal sets. When k = 0, the first
alternative gives an empty cut and the empty linkage. -/
theorem sep1_2 [Fintype V] (no : ¬ Grid.Linkage G X Y (k+1)) :
    ∃ A B, Grid.Separation G A B ∧ X ⊆ A ∧ Y ⊆ B ∧
      (∀ v, ∀ hv : v ∈ A ∩ B, ∃ x : A, x.val ∈ X ∧
        ∃ p : (G.induce A).Walk ⟨v,hv.1⟩ x, p.IsPath) ∧
      (((A ∩ B).ncard = k ∧ Inside G B (A ∩ B) Y k) ∨
        ((A ∩ B).ncard < k ∧ A ∩ B ⊆ Y)) := by
  obtain ⟨A,B,h,link,cases⟩ := sep1_2_rooted no
  refine ⟨A,B,h.sep,h.left,h.right,?_,cases.imp_left fun eq => ⟨eq,eq ▸ link⟩⟩
  intro v hv
  obtain ⟨x,hx,C,sub,conn,cx,cv⟩ := h.root v hv.1
  have via : (G.induce A).Reachable ⟨v,hv.1⟩ ⟨x,h.left hx⟩ :=
    (conn ⟨v,cv⟩ ⟨x,cx⟩).map (G.induceHomOfLE sub).toHom
  exact ⟨_,hx,via.exists_isPath⟩

#print axioms Optimal.neighbor
#print axioms Optimal.small
#print axioms Optimal.glue
#print axioms Optimal.linked
#print axioms sep1_2_rooted
#print axioms sep1_2
end GNRS.Fan
