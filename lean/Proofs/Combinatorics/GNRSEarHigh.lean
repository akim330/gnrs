module

public import Proofs.Combinatorics.GNRSEarDraft
public import Proofs.Combinatorics.GNRSBendPlanar

/-!
# A large planar transaction from failure of the depth bound

Each linkage path at the offending cut has a subconnection with just
two rim contacts, on opposite sides of the cut. The trimmed family
is a transaction. Apply the endpoint dichotomy to obtain a large
planar subfamily or a forbidden crooked transaction.
-/

@[expose] public section

noncomputable section
namespace GNRS.Ear
open SimpleGraph Disc Set

variable {V : Type*} {G : SimpleGraph V} {S : Set V} {n t k m d : ℕ} {f : Fin n → V}

lemma of_linkage (inj : Function.Injective f) (inside : Set.range f ⊆ S)
    (h : Grid.Linkage (Steiner.internal G S)
      (f '' {i | i.val < t}) (f '' {i | t ≤ i.val}) d) :
    ∃ (a b : Fin d → Fin n) (U : Fin d → Set V), Draft G S f a b U ∧
      (∀ i, (a i).val < t) ∧ ∀ i, t ≤ (b i).val := by
  let X := f '' {i | i.val < t}
  let Y := f '' {i | t ≤ i.val}
  have apart : Disjoint X Y := by
    rw [Set.disjoint_left]
    rintro _ ⟨i,h,rfl⟩ ⟨j,k,e⟩
    have h1 : i.val < t := h
    have h2 : t ≤ j.val := k
    have e2 := inj e
    omega
  have cover : Set.range f ⊆ X ∪ Y := by
    rintro _ ⟨i,rfl⟩
    exact (lt_or_ge i.val t).imp (fun h => ⟨i,h,rfl⟩) (fun h => ⟨i,h,rfl⟩)
  obtain ⟨x,y,p,leg,disj⟩ := h
  let A := fun i => {z | z ∈ (p i).support}
  have one (i) : ∃ a : Fin n, a.val < t ∧ ∃ b : Fin n, t ≤ b.val ∧
      ∃ U ⊆ A i, Thread G S (Set.range f) (f a) (f b) U := by
    obtain ⟨left,right,_⟩ := leg i
    have c := (p i).connected_induce_support
    have cs : (G.induce (A i)).Connected := c.mono fun u v e => (show (Steiner.internal G S).Adj u.val v.val from e).1
    have sub : A i ⊆ S := by
      intro v hv
      have sx := inside (Set.image_subset_range _ _ left)
      exact propagate c (p i).start_mem_support sx (fun _ _ _ _ e _ => e.2.2) hv
    obtain ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,u⟩ := thread_between sub cs
      ⟨x i,(p i).start_mem_support,left⟩ ⟨y i,(p i).end_mem_support,right⟩ apart
      (Set.image_subset_range _ _) (Set.image_subset_range _ _) (inter_subset_right.trans cover)
    exact ⟨a,ha,b,hb,u⟩
  choose a left b right U sub path using one
  refine ⟨a,b,U,⟨fun i e => (path i).ne (congrArg _ e),fun i => (path i).route inj,
    ?_⟩,left,right⟩
  exact fun i j ne => Set.disjoint_left.mpr fun z hi hj =>
    disj i j ne z (sub i hi) (sub j hj)

lemma high (inj : Function.Injective f) (inside : Set.range f ⊆ S)
    (hk : 4 ≤ k) (hm : 1 ≤ m) (size : m + k - 2 ≤ d)
    (absent : ¬ Crooked G S f k)
    (bad : ¬ Depth.Bounded (Steiner.internal G S) f d) :
    ∃ (t : ℕ) (a b : Fin d → Fin n) (U : Fin d → Set V), Draft G S f a b U ∧
      (∀ i, (a i).val < t) ∧ (∀ i, t ≤ (b i).val) ∧
      ∃ M ⊆ chords a b, M.card = m ∧ Bend.Planar M := by
  unfold Depth.Bounded at bad
  push Not at bad
  obtain ⟨t,pos,small,h⟩ := bad
  obtain ⟨a,b,U,r,left,right⟩ := of_linkage inj inside h
  have tr : Bend.Transaction (chords a b) := by
    refine ⟨⟨0,by omega⟩,⟨t,small⟩,r.banks ?_⟩
    intro i
    have l := left i
    have u := right i
    unfold Bend.Split Bend.Through Bend.Between
    simp only [Fin.lt_def,Fin.ext_iff]
    omega
  rcases Bend.planar_or_crooked r.matching tr hm hk
      (by rw [r.card,Fintype.card_fin]; exact size) with p|⟨N,sub,count,c⟩
  · exact ⟨t,a,b,U,r,left,right,p⟩
  obtain ⟨W,w⟩ := r.realize
  exact (absent ⟨N,W,c,count,w.mono sub⟩).elim
end GNRS.Ear
