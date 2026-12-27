import Proofs.Combinatorics.GNRSDepthNarrow

/-!
# Keeping genuine cell graphs during reconstruction

The new apex charge is the union of the deletions in the chosen
cell and the vertices paid for at the final split. Neither set can
hit a passive cell. The same excluded balanced biclique parameter
therefore suffices for the following stage.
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

variable (h : Surface.System G Z D cell vortex)
    (ok : Faithful G Z cell vortex)
    (step : Advance D (cell i) (vortex i) C₀ C Y F)
    (real : Narrow (vortex i) F C Y)
    (part : Assignment T C F M W₀ block)

include h ok step real part

theorem install_faithful :
    Faithful G (Z ∪ (Y ∪ W₀)) (revise {i} cell block)
      (revise {i} vortex (Assignment.graph F W₀ block)) := by
  intro j
  obtain ⟨j|j,rfl⟩ := (index ({i} : Set (Fin q)) n).surjective j
  · rw [old,old]
    have sub : Y ∪ W₀ ⊆ cell i := Set.union_subset step.paid (part.paid.trans step.sub)
    have dis := Set.disjoint_left.mp (h.apart j i j.property)
    intro x a y b e
    obtain ⟨adj,u,v⟩ := ok _ x a y b e
    exact ⟨adj,not_or.mpr ⟨u,fun m => dis a (sub m)⟩,not_or.mpr ⟨v,fun m => dis b (sub m)⟩⟩
  rw [add,add]
  have local_real : Narrow F (Assignment.graph F W₀ block j) (block j) W₀ :=
    fun _ _ _ _ e => ⟨e.1,e.2.1.2,e.2.2.2⟩
  exact (ok.narrow i).trans (real.trans local_real (part.sub j)) ((part.sub j).trans step.sub)

/-- Installation with explicit updated graphs and unchanged
exclusion order. The revised index type has q minus one plus n
elements. -/
theorem rejoin [Finite V] (names : H = Set.range M) (no : NoBiclique G Z m) :
    ∃ D' : Surface T (Set.range (revise {i} L M)) e,
      Surface.System G (Z ∪ (Y ∪ W₀)) D' (revise {i} cell block)
        (revise {i} vortex (Assignment.graph F W₀ block)) ∧
      Faithful G (Z ∪ (Y ∪ W₀)) (revise {i} cell block)
        (revise {i} vortex (Assignment.graph F W₀ block)) ∧
      NoBiclique G (Z ∪ (Y ∪ W₀)) m ∧
      ∀ x y, D'.Edge x y ↔ C₀.Edge x y := by
  obtain ⟨D',sys,edges⟩ := h.install step part names
  exact ⟨D',sys,h.install_faithful ok step real part,no.enlarge Set.subset_union_left,edges⟩

#print axioms install_faithful
#print axioms rejoin

end System
end Surface
end GNRS.Depth
