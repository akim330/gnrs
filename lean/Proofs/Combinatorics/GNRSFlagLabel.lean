import Proofs.Combinatorics.GNRSFlagBoundary

/-!
# Counting boundary components by labels

A label invariant along both moves descends to the boundary
quotient. A surjective labeling bounds its size from below, with
strict inequality if some label occurs on distinct components.
If invariance requires identifying two labels the bound loses at
most one. This last estimate works for a twist as well.
-/

noncomputable section
open scoped Classical
namespace GNRS.Vortex.FlagMap

variable {W I L : Type*} {G : SimpleGraph W} (D : FlagMap G I)
  {R : Set (Sym2 W)} {i j : I}

/-- A function on boundary components obtained from a local coloring. -/
def read (f : I → L) (hm : ∀ i, f (D.mate R i) = f i) (hc : ∀ i, f (D.c i) = f i) :
    D.boundary R → L := Quot.lift f (by
  intro i j e
  rcases e with rfl | rfl
  · exact (hm _).symm
  · exact (hc _).symm)

lemma read_onto {f : I → L} (hf : Function.Surjective f)
    (hm : ∀ i, f (D.mate R i) = f i) (hc : ∀ i, f (D.c i) = f i) :
    Function.Surjective (D.read f hm hc) := by
  intro y
  obtain ⟨x,rfl⟩ := hf y
  exact ⟨D.place R x,rfl⟩

variable [Finite I]

lemma read_le {f : I → L} (hf : Function.Surjective f)
    (hm : ∀ i, f (D.mate R i) = f i) (hc : ∀ i, f (D.c i) = f i) :
    Nat.card L ≤ Nat.card (D.boundary R) :=
  Nat.card_le_card_of_surjective _ (D.read_onto hf hm hc)

/-- Equality of cardinalities upgrades label invariance to exact
recognition of components. -/
lemma read_exact {f : I → L} (hf : Function.Surjective f)
    (hm : ∀ i, f (D.mate R i) = f i) (hc : ∀ i, f (D.c i) = f i)
    (le : Nat.card (D.boundary R) ≤ Nat.card L) :
    D.place R i = D.place R j ↔ f i = f j :=
  ⟨D.place_constant f hm hc, fun eq => ((D.read_onto hf hm hc).bijective_of_nat_card_le le).injective
    (a₁ := D.place R i) (a₂ := D.place R j) eq⟩

/-- Change just the label `a` to `b`. One extra element in the
domain of the descended function restores surjectivity. -/
lemma read_one {f : I → L} (hf : Function.Surjective f) (a b : L)
    (hm : ∀ i, f (D.mate R i) = f i ∨
      (f (D.mate R i) = a ∧ f i = b) ∨ (f (D.mate R i) = b ∧ f i = a))
    (hc : ∀ i, f (D.c i) = f i) :
    Nat.card L ≤ Nat.card (D.boundary R) + 1 := by
  let g (i) := if f i = a then b else f i
  have m (i) : g (D.mate R i) = g i := by
    unfold g
    rcases hm i with h | ⟨x,y⟩ | ⟨x,y⟩
    · rw [h]
    · simp [x,y]
    · simp [x,y]
  have c (i) : g (D.c i) = g i := by simp [g,hc]
  let h : Option (D.boundary R) → L := fun o => Option.elim o a (D.read g m c)
  have onto : Function.Surjective h := by
    intro z
    by_cases eq : z = a
    · exact ⟨none,eq.symm⟩
    obtain ⟨i,rfl⟩ := hf z
    exact ⟨some (D.place R i),show g i = f i from ite_eq_right eq⟩
  let := Fintype.ofFinite (D.boundary R)
  simpa only [Nat.card_eq_fintype_card, Fintype.card_option] using
    Nat.card_le_card_of_surjective h onto

#print axioms read_onto
#print axioms read_le
#print axioms read_exact
#print axioms read_one

end GNRS.Vortex.FlagMap
