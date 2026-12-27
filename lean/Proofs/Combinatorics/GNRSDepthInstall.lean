import Proofs.Combinatorics.GNRSDepthLow

/-!
# Installing completed surgeries into the surrounding system

Only the selected cell participates. All passive indices are kept
with their original graphs and perimeters. Additional apices come
from the strip surgeries and the final separation.
-/

noncomputable section
open scoped Classical
namespace GNRS.Depth
open SimpleGraph Vortex

universe u
variable {V : Type u}

open Relation Disc
variable {J K W : Type u} {P : J → V → V → Prop} {Q : K → V → V → Prop}
  {S T : Set V} {d e n : ℕ} {x y z t u v : V} {i j k : J}

variable {R : Set (List V)} {g q p : ℕ} {L : Fin q → List V} {η : V → W}

open Structure
variable {G : SimpleGraph V} {a k m : ℕ} {Z C : Set V}
  {A : Surface S (Set.range L) (g+q)} {cell : Fin q → Set V}
  {vortex : Fin q → SimpleGraph V}

namespace Surface
open Function
variable {D : Surface S (Set.range L) d} {U : Set (Fin q)} {i j : Fin q}

namespace System
variable {n : ℕ} {s : Fin n} {Y : Set V} {M : Fin n → List V}
  {block : Fin n → Set V} {net : Fin n → SimpleGraph V}
  {B : Surface (S ∪ T) (Set.range M ∪ L '' Uᶜ) e}

variable {W₀ : Set V} {F : SimpleGraph V} {U₀ : Set V}
    {H : Set (List V)} {C₀ : Surface T (H ∪ others L i) e}

theorem window (h : Surface.System G Z D cell vortex) (i : Fin q) :
    Window S (cell i) {L i} (others L i) := by
  refine ⟨(h.meet i).trans exposed_one.symm,?_⟩
  rintro x y ⟨_,⟨j,off,rfl⟩,m⟩
  exact Set.disjoint_left.mp (h.apart j i off) (h.inside j m.left)

theorem install_aux [Finite V] (h : Surface.System G Z D cell vortex)
    (step : Advance D (cell i) (vortex i) C₀ C Y F)
    (part : Assignment T C F M W₀ block) (names : H = Set.range M)
    (eq : S ∪ U₀ = T) (sub : U₀ ⊆ cell i) :
    ∃ D' : Surface T (Set.range (revise {i} L M)) e,
      Surface.System G (Z ∪ (Y ∪ W₀)) D' (revise {i} cell block)
        (revise {i} vortex (Assignment.graph F W₀ block)) ∧
      ∀ x y, D'.Edge x y ↔ C₀.Edge x y := by
  subst T H
  have rel : others L i = L '' ({i} : Set (Fin q))ᶜ := rfl
  let B := C₀.reindex (congrArg (Set.range M ∪ ·) rel)
  have cert : Replacement D cell vortex {i} (Y ∪ W₀) B block
      (Assignment.graph F W₀ block) := by
    refine ⟨by rw [selected_one]; exact sub,?_,?_,?_,part.apart,part.meet,part.orders,
      step.kept,?_⟩
    · rw [selected_one]
      exact Set.union_subset step.paid (part.paid.trans step.sub)
    · rw [selected_one]
      exact fun j => (part.sub j).trans step.sub
    · rw [selected_one]
      intro x hx
      rcases step.cover hx with (u|u)|u
      · exact .inl (.inl u)
      · by_cases m : x ∈ W₀
        · exact .inr (.inr m)
        exact .inl (.inr (part.cover x ⟨u,m⟩))
      exact .inr (.inl u)
    rintro j (rfl : j = i) x hx y hy adj
    rcases step.edges x ⟨hx.1,fun a => hx.2 (.inl a)⟩ y ⟨hy.1,fun a => hy.2 (.inl a)⟩ adj
        with a|⟨u,v,a⟩
    · exact .inl a
    exact .inr (part.edge ⟨u,fun z => hx.2 (.inr z)⟩ ⟨v,fun z => hy.2 (.inr z)⟩ a)
  exact ⟨anew B,cert.transport h,fun _ _ => Iff.rfl⟩

theorem install [Finite V] (h : Surface.System G Z D cell vortex)
    (step : Advance D (cell i) (vortex i) C₀ C Y F)
    (part : Assignment T C F M W₀ block) (names : H = Set.range M) :
    ∃ D' : Surface T (Set.range (revise {i} L M)) e,
      Surface.System G (Z ∪ (Y ∪ W₀)) D' (revise {i} cell block)
        (revise {i} vortex (Assignment.graph F W₀ block)) ∧
      ∀ x y, D'.Edge x y ↔ C₀.Edge x y :=
  h.install_aux step part names step.enlarge Set.inter_subset_right

#print axioms window
#print axioms install_aux
#print axioms install

end System
end Surface
end GNRS.Depth
