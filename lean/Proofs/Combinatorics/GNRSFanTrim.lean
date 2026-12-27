import Proofs.Combinatorics.GNRSFanBasic

/-!
# Trimming a saturated linkage beyond a separator

This implements the deletion in Step 15 of KTW, `secMainLemma_exact.tex`.
A linkage of size equal to the order of the separator must start at
every separator vertex. Hence every path avoids the entire separator
after its initial vertex. Disjointness excludes visits to the other
starts, and simplicity excludes returns to its own start.
-/

namespace GNRS.Fan
open SimpleGraph Set

variable {V : Type*} {G : SimpleGraph V} {A B Y : Set V} {m : ℕ}

/-- Simultaneous enumerations of the cut and the trimmed starts.
Matching corresponding vertices gives a bijection along edges of G. -/
theorem trim_matched [Fintype V] (card : (A ∩ B).ncard = m) (free : Disjoint (A ∩ B) Y)
    (link : Inside G B (A ∩ B) Y m) :
    ∃ s w : Fin m → V, Function.Injective s ∧ range s = A ∩ B ∧
      Function.Injective w ∧ range w ⊆ B \ A ∧
      (∀ i, G.Adj (s i) (w i)) ∧ Inside G (B \ A) (range w) Y m := by
  obtain ⟨a,b,p,ends,apart⟩ := link
  let s (i : Fin m) := (a i).val
  let w (i : Fin m) := (p i).snd.val
  have inj : Function.Injective s := by
    intro i j e
    by_contra ne
    have eq : a i = a j := Subtype.ext e
    exact apart i j ne _ (p i).start_mem_support (eq.symm ▸ (p j).start_mem_support)
  have cover : range s = A ∩ B := by
    refine eq_of_subset_of_ncard_le (range_subset_iff.mpr fun i => (ends i).1) ?_
    rw [ncard_range_of_injective inj, Nat.card_fin, card]
  have step (i : Fin m) : ¬ (p i).Nil := by
    apply Walk.not_nil_of_ne
    intro e
    have h : (a i).val ∈ Y := e.symm ▸ (show (b i).val ∈ Y from (ends i).2.1)
    exact Set.disjoint_left.mp free (ends i).1 h
  have old {i : Fin m} {z : B} (h : z ∈ (p i).tail.support) : z ∈ (p i).support := by
    rw [← Walk.cons_support_tail (step i)]
    exact List.mem_cons_of_mem _ h
  -- Saturation rules out every cut vertex from every tail.
  have openSide (i : Fin m) (z : B) (hz : z ∈ (p i).tail.support) : z.val ∈ B \ A := by
    refine ⟨z.property, fun h => ?_⟩
    have mcut : z.val ∈ range s := cover.symm ▸ (show z.val ∈ A ∩ B from ⟨h,z.property⟩)
    obtain ⟨j,eq⟩ := mcut
    have e : a j = z := Subtype.ext eq
    by_cases ij : i = j
    · subst j
      have nd := (ends i).2.2.support_nodup
      rw [← Walk.cons_support_tail (step i), List.nodup_cons] at nd
      exact nd.1 (e.symm ▸ hz)
    exact apart i j ij z (old hz) (e ▸ (p j).start_mem_support)
  have winj : Function.Injective w := by
    intro i j h
    by_contra ne
    have e : (p j).snd = (p i).snd := Subtype.ext h.symm
    exact apart i j ne _ (old (p i).tail.start_mem_support)
      (e ▸ old (p j).tail.start_mem_support)
  refine ⟨s,w,inj,cover,winj,range_subset_iff.mpr (fun i =>
      openSide i _ (p i).tail.start_mem_support),fun i => (p i).adj_snd (step i),?_⟩
  -- Map the tails back to G and induce them again, now on the open side.
  let q (i : Fin m) : G.Walk (w i) (b i).val := (p i).tail.map (Embedding.induce B).toHom
  have back {i : Fin m} {z : V} (h : z ∈ (q i).support) :
      ∃ u ∈ (p i).tail.support, u.val = z := by
    change z ∈ ((p i).tail.map (Embedding.induce B).toHom).support at h
    rw [Walk.support_map] at h
    exact List.mem_map.mp h
  have inside (i : Fin m) (z : V) (h : z ∈ (q i).support) : z ∈ B \ A := by
    obtain ⟨u,hu,rfl⟩ := back h
    exact openSide i u hu
  refine ⟨_,_,fun i => (q i).induce (B \ A) (inside i),?_,?_⟩
  · intro i
    refine ⟨mem_range_self i, (ends i).2.1, Walk.isPath_induce.mpr ?_⟩
    exact (ends i).2.2.tail.map Subtype.val_injective
  · intro i j ne z hi hj
    rw [Walk.support_induce,List.mem_attachWith] at hi hj
    obtain ⟨u,hu,eu⟩ := back hi
    obtain ⟨v,hv,ev⟩ := back hj
    have eq : v = u := Subtype.ext (ev.trans eu.symm)
    exact apart i j ne u (old hu) (eq ▸ old hv)

/-- Delete the cut from a full linkage to a target beyond it.
The remaining paths start at distinct neighbors in the open side. -/
theorem trim [Fintype V] (card : (A ∩ B).ncard = m) (free : Disjoint (A ∩ B) Y)
    (link : Inside G B (A ∩ B) Y m) :
    ∃ W : Set V, W ⊆ B \ A ∧ W.ncard = m ∧
      (∀ w ∈ W, ∃ v ∈ A ∩ B, G.Adj v w) ∧ Inside G (B \ A) W Y m := by
  obtain ⟨s,w,_,cut,inj,sub,edge,paths⟩ := trim_matched card free link
  refine ⟨range w,sub,by rw [ncard_range_of_injective inj, Nat.card_fin],?_,paths⟩
  rintro _ ⟨i,rfl⟩
  exact ⟨s i,cut ▸ mem_range_self i,edge i⟩

#print axioms trim_matched
#print axioms trim
end GNRS.Fan
