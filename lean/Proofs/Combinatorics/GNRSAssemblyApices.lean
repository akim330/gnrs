import Proofs.Combinatorics.GNRSMinorSize
import Proofs.Combinatorics.GNRSRealSuppression
import Mathlib.Data.Set.Card

/-!
# Clique models under deletion of exceptional vertices

The geodesic deletion argument, the cellular structure theorem and
assembly need the same two facts about retaining branches. Keep the
proofs independent of all geometric and metric inputs. The original
declaration names are preserved for the three applications.
-/

noncomputable section
open scoped Classical
namespace GNRS
open SimpleGraph Problem Finset

namespace Geodesic

variable {V I : Type*} {G : SimpleGraph V} {B : I → Set V} {Z : Set V}

/-- Indexing by any family of branches avoiding `Z` gives a model
in the induced complement. -/
theorem remaining (hc : ∀ i, (G.induce (B i)).Connected)
    (hd : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (ht : ∀ i j, (⊤ : SimpleGraph I).Adj i j → ∃ x ∈ B i, ∃ y ∈ B j, G.Adj x y)
    (S : Finset I) (avoid : ∀ i ∈ S, ∀ x ∈ B i, x ∉ Z) :
    Minor (⊤ : SimpleGraph S) (G.induce Zᶜ) := by
  let p (i : S) (x : B i.val) : ↥(Zᶜ) := ⟨x.val, avoid _ i.property _ x.property⟩
  refine minor_of_images (fun i : S => B i.val) (fun i => hc i.val) ?_ p ?_ ?_
  · exact fun _ _ e => ht _ _ ((top_adj _ _).mpr (fun a => e.ne (Subtype.ext a)))
  · intro i j ne x y he
    have eq : x.val = y.val := congrArg Subtype.val he
    have nx : i.val ≠ j.val := fun e => ne (Subtype.ext e)
    exact Set.disjoint_left.mp (hd _ _ nx) x.property (eq.symm ▸ y.property)
  · exact fun _ _ _ _ e _ => e

#print axioms remaining
end Geodesic

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {r a : ℕ}

/-- At most one branch of a clique minor can be lost per deleted
vertex. We use the full induced complement, which can be empty. -/
theorem Problem.Minor.add_apices {Z : Set V} (hZ : Z.ncard ≤ a)
    (ex : ¬ Minor (⊤ : SimpleGraph (Fin r)) (G.induce Zᶜ)) :
    ¬ Minor (⊤ : SimpleGraph (Fin (r + a))) G := by
  rintro ⟨B,hc,hd,ht⟩
  let S := univ.filter (fun i => ∃ x ∈ B i, x ∈ Z)
  have meet (i : S) : ∃ x ∈ B i.val, x ∈ Z := (mem_filter.mp i.property).2
  choose x hx hz using meet
  let f : S → Z := fun i => ⟨x i,hz i⟩
  have inj : Function.Injective f := by
    intro i j he
    have eq : x i = x j := congrArg Subtype.val he
    by_contra ne
    exact Set.disjoint_left.mp (hd _ _ (Subtype.val_injective.ne ne)) (hx i) (eq.symm ▸ hx j)
  have bound := Nat.card_le_card_of_injective _ inj
  rw [Nat.card_coe_set_eq (s := Z),Nat.card_eq_fintype_card,Fintype.card_coe] at bound
  have avoid : ∀ i ∈ Sᶜ, ∀ v ∈ B i, v ∉ Z := by
    intro i hi v hv h
    exact mem_compl.mp hi (mem_filter.mpr ⟨mem_univ _,v,hv,h⟩)
  have rest := (Geodesic.remaining hc hd ht _ avoid).card_lt ex
  rw [Nat.card_eq_fintype_card,Fintype.card_coe] at rest
  have sum := S.card_add_card_compl
  rw [Fintype.card_fin] at sum
  omega

#print axioms Problem.Minor.add_apices
end GNRS
