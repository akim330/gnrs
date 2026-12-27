import Proofs.Combinatorics.GNRSVortexFill
import Proofs.Combinatorics.GNRSRealSuppression
import Proofs.Combinatorics.GNRSMinorSize

/-!
# Excluding a clique in the one-vortex host

Split a clique model according to whether its branches meet the
vortex region. The branches avoiding it survive in the base. The
other branches survive in a quotient chosen to preserve their labels.
Thus exclusion in the base and in all such quotients implies exclusion
in the full graph, with no metric hypothesis or surface theorem.
This supplies the input to the padding step of `lem:sphere`.
-/

noncomputable section
open scoped Classical
namespace GNRS.Vortex.Base
open SimpleGraph Problem Steiner

variable {V I : Type*} {G F : SimpleGraph V} {Z : Set V}
  {r s : ℕ} (D : Base G Z F)

include D

/-- Every edge within or between the indicated branches belongs to
the base as soon as the branches avoid the region. -/
lemma missed (A : I → Set V) (hc : ∀ i, (G.induce (A i)).Connected)
    (hd : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (ht : ∀ i j, (⊤ : SimpleGraph I).Adj i j → ∃ x ∈ A i, ∃ y ∈ A j, G.Adj x y)
    (avoid : ∀ i, ¬ ∃ x ∈ A i, x ∈ Z) :
    Minor (⊤ : SimpleGraph I) F := by
  apply minor_of_images A hc ht (fun _ x => x.val)
  · intro i j hij x y he
    have hx := x.property
    rw [he] at hx
    exact Set.disjoint_left.mp (hd i j hij) hx y.property
  · intro i j x y e _
    exact (D.cover x y e).resolve_right fun h => avoid i ⟨x, x.property, h.1⟩

/-- Distinct marked branches receive disjoint label sets. All
surviving adjacencies are adjacencies of the full quotient. -/
lemma marked [Finite V] (gc : G.Connected) (hz : Z.Nonempty)
    (A : I → Set V) (hc : ∀ i, (G.induce (A i)).Connected)
    (hd : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (ht : ∀ i j, (⊤ : SimpleGraph I).Adj i j → ∃ x ∈ A i, ∃ y ∈ A j, G.Adj x y)
    (meet : ∀ i, ∃ x ∈ A i, x ∈ Z) :
    ∃ f : V → Z, Labeled F Z ∅ f ∧ Minor (⊤ : SimpleGraph I) (quotient G f) := by
  obtain ⟨f, hf, keep⟩ := D.preserve gc hz hc hd meet
  refine ⟨f, hf, ?_⟩
  apply minor_of_images A hc ht (fun _ x => f x.val)
  · intro i j hij x y he
    have hx := keep i x x.property
    rw [he] at hx
    exact Set.disjoint_left.mp (hd i j hij) hx (keep j y y.property)
  · intro i j x y e hne
    exact ⟨hne, x, y, rfl, rfl, e⟩

/-- A construction specific to the clique model is allowed, since
the quotient hypothesis covers every connected-fiber labeling. -/
theorem excludes [Finite V] (gc : G.Connected)
    (base : ¬ Minor (⊤ : SimpleGraph (Fin r)) F)
    (all : ∀ f : V → Z, Labeled F Z ∅ f → ¬ Minor (⊤ : SimpleGraph (Fin s)) (quotient G f)) :
    ¬ Minor (⊤ : SimpleGraph (Fin (r + s))) G := by
  rintro ⟨A, hc, hd, ht⟩
  by_cases hz : Z.Nonempty
  · let hit (i : Fin (r + s)) := ∃ x ∈ A i, x ∈ Z
    have left := D.missed (fun i : {i // ¬ hit i} => A i.val)
      (fun i => hc i.val) (fun i j h => hd _ _ (Subtype.val_injective.ne h))
      (fun i j e => ht _ _ ((top_adj _ _).mpr (Subtype.val_injective.ne e.ne)))
      (fun i => i.property)
    obtain ⟨f, hf, right⟩ := D.marked gc hz (fun i : {i // hit i} => A i.val)
      (fun i => hc i.val) (fun i j h => hd _ _ (Subtype.val_injective.ne h))
      (fun i j e => ht _ _ ((top_adj _ _).mpr (Subtype.val_injective.ne e.ne)))
      (fun i => i.property)
    have h₁ := left.card_lt base
    have h₂ := right.card_lt (all f hf)
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_fin] at h₁
    rw [Nat.card_eq_fintype_card] at h₂
    omega
  · exact Minor.exclude_larger base (Nat.le_add_right r s)
      (D.missed A hc hd ht (by rintro _ ⟨x, _, hx⟩; exact hz ⟨x, hx⟩))

/-- Equivalent input phrased on the base quotient with exactly its
vortex edges reinstalled, as used for the width argument. -/
theorem excludes_union [Finite V] (gc : G.Connected)
    (base : ¬ Minor (⊤ : SimpleGraph (Fin r)) F)
    (all : ∀ f : V → Z, Labeled F Z ∅ f →
      (quotient F f ⊔ (G \ F).induce Z).Connected →
      ¬ Minor (⊤ : SimpleGraph (Fin s)) (quotient F f ⊔ (G \ F).induce Z)) :
    ¬ Minor (⊤ : SimpleGraph (Fin (r + s))) G := by
  apply D.excludes gc base
  intro f hf
  have hc := (D.labeled hf).connected gc
  rw [D.reinstall_eq hf] at hc ⊢
  exact all f hf hc

#print axioms missed
#print axioms marked
#print axioms excludes
#print axioms excludes_union

end GNRS.Vortex.Base
