import Proofs.Combinatorics.GNRSAssemblyMetric

/-!
# Clique models in an arbitrary tree decomposition

Meeting the same decomposition bag is a Helly property for a finite
family of connected sets touching in pairs. Choose the last among
their first occurrences using Mathlib's extrema on finite sets. The
walk crossing lemma proves that this particular bag works, with no
connectedness of the ambient graph or nonempty adhesion condition.
-/

noncomputable section
namespace GNRS.Assembly.Decomposition
open SimpleGraph Problem

variable {V I : Type*} {G : SimpleGraph V} {n w : ℕ} (T : Decomposition G n)
  {A : Set V} {i j t : Fin (n+1)}

/-- The bag meets the given set. -/
def Hits (A : Set V) (i : Fin (n+1)) : Prop :=
  ∃ x ∈ A, x ∈ T.bag i

lemma first_hit (h : (G.induce A).Connected) :
    ∃ i, T.Hits A i ∧ ∀ j, T.Hits A j → i ≤ j := by
  obtain ⟨x,hx⟩ := h.nonempty
  obtain ⟨k,hk⟩ := T.cover x
  exact Set.exists_min_image {i | T.Hits A i} id (Set.toFinite _) ⟨k,x,hx,hk⟩

/-- A connected set straddling the incoming edge hits both bags. -/
lemma hits_both (h : (G.induce A).Connected) (hi : T.Hits A i) (hj : T.Hits A j)
    (below : T.Below i t) (out : ¬ T.Below j t) :
    T.Hits A t ∧ T.Hits A (T.parent t) := by
  obtain ⟨x,hx,xi⟩ := hi
  obtain ⟨y,hy,yj⟩ := hj
  obtain ⟨p⟩ := h.preconnected ⟨x,hx⟩ ⟨y,hy⟩
  have nz : t ≠ 0 := by rintro rfl; exact out (T.below_root j)
  let f : G.induce A →g G := (Embedding.induce A).toHom
  obtain ⟨z,hz,mem⟩ := T.visits (p.map f) below out xi yj
  rw [Walk.support_map, List.mem_map] at mem
  obtain ⟨z,_,rfl⟩ := mem
  exact ⟨⟨_, z.property, ((input_iff nz).mp hz).1⟩,
    ⟨_, z.property, ((input_iff nz).mp hz).2⟩⟩

/-- Any bag meeting a connected set is below its first occurrence.
Otherwise the parent would have been an earlier occurrence. -/
lemma below_first (h : (G.induce A).Connected) (ht : T.Hits A t)
    (first : ∀ j, T.Hits A j → t ≤ j) (hi : T.Hits A i) : T.Below i t := by
  by_contra out
  have nz : t ≠ 0 := by rintro rfl; exact out (T.below_root i)
  exact (T.earlier t nz).not_ge (first _ (T.hits_both h ht hi .refl out).2)

/-- Finite subtree Helly in the form needed for branch sets. -/
theorem common_hit [Finite I] (B : I → Set V)
    (hc : ∀ i, (G.induce (B i)).Connected)
    (pair : ∀ i j, i ≠ j → ∃ k, T.Hits (B i) k ∧ T.Hits (B j) k) :
    ∃ k, ∀ i, T.Hits (B i) k := by
  cases isEmpty_or_nonempty I with
  | inl h => exact ⟨0,fun i => isEmptyElim i⟩
  | inr h =>
    let := Fintype.ofFinite I
    choose a ha least using fun i => T.first_hit (hc i)
    obtain ⟨i,_,maxi⟩ := Finset.univ.exists_max_image a Finset.univ_nonempty
    refine ⟨a i, fun j => ?_⟩
    rcases (maxi j (Finset.mem_univ _)).lt_or_eq with lt | eq
    · have ne : i ≠ j := fun h => lt.ne (congrArg a h.symm)
      obtain ⟨k,hik,hjk⟩ := pair i j ne
      have below := T.below_first (hc i) (ha i) (least i) hik
      exact (T.hits_both (hc j) hjk (ha j) below (fun h => lt.not_ge h.le)).1
    · exact eq ▸ ha j

/-- A complete minor needs distinct vertices in a single bag.
The parameter bounds bag cardinality, one more than width. -/
theorem excludes [Finite V] (small : ∀ i, (T.bag i).ncard ≤ w) :
    ¬ Minor (⊤ : SimpleGraph (Fin (w+1))) G := by
  rintro ⟨B,hc,hd,ht⟩
  have pair (i j : Fin (w+1)) (ne : i ≠ j) : ∃ k, T.Hits (B i) k ∧ T.Hits (B j) k := by
    obtain ⟨x,hx,y,hy,e⟩ := ht _ _ ((top_adj _ _).mpr ne)
    obtain ⟨k,xi,yi⟩ := T.edge e
    exact ⟨k,⟨x,hx,xi⟩,⟨y,hy,yi⟩⟩
  obtain ⟨k,meet⟩ := T.common_hit B hc pair
  choose x hx mem using meet
  let f : Fin (w+1) → T.bag k := fun i => ⟨x i,mem i⟩
  have inj : Function.Injective f := by
    intro i j he
    have eq : x i = x j := congrArg Subtype.val he
    by_contra ne
    exact Set.disjoint_left.mp (hd i j ne) (hx i) (eq.symm ▸ hx j)
  have h := Nat.card_le_card_of_injective _ inj
  rw [Nat.card_fin, Nat.card_coe_set_eq] at h
  exact (Nat.not_succ_le_self _) (h.trans (small k))

#print axioms first_hit
#print axioms hits_both
#print axioms below_first
#print axioms common_hit
#print axioms excludes

end GNRS.Assembly.Decomposition
