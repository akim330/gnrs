import Proofs.Combinatorics.GNRSDepthReplacement

/-!
# Global preservation of the cell system

The enlargement and the replacement cells remain in the previous
region. Every selected vertex stays active or becomes exceptional.
Consequently the residual flaps are unchanged, and each of their
nonexceptional rims is a subset of its old rim.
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

namespace Replacement
variable (h : Surface.System G Z D cell vortex)
  (w : Replacement D cell vortex U Y B block net)

theorem old_region : selected cell U ⊆ unionCells S cell := by
  rintro x ⟨i,_,m⟩
  exact .inr ⟨i,m⟩

include w

theorem no_growth :
    unionCells (S ∪ T) (revise U cell block) ⊆ unionCells S cell := by
  rintro x ((h|h)|⟨j,m⟩)
  · exact .inl h
  · exact old_region (w.inserted h)
  obtain ⟨j|j,rfl⟩ := (index U n).surjective j
  · rw [old] at m
    exact .inr ⟨j,m⟩
  rw [add] at m
  exact old_region (w.sub _ m)

theorem all_region :
    unionCells (S ∪ T) (revise U cell block) ∪ (Z ∪ Y) = unionCells S cell ∪ Z := by
  ext x
  constructor
  · rintro (m|z|y)
    · exact .inl (w.no_growth m)
    · exact .inr z
    exact .inl (old_region (w.erased y))
  rintro ((m|⟨i,k⟩)|z)
  · exact .inl (.inl (.inl m))
  · by_cases a : i ∈ U
    · rcases w.cover (show x ∈ selected cell U from ⟨i,a,k⟩) with (m|⟨j,u⟩)|o
      · exact .inl (.inl m)
      · exact .inl (.inr ⟨index U n (.inr j),by rwa [add]⟩)
      exact .inr (.inr o)
    exact .inl (.inr ⟨index U n (.inl ⟨i,a⟩),by rw [old]; exact k⟩)
  exact .inr (.inl z)

include h

theorem transport [Finite V] :
    Surface.System G (Z ∪ Y) (anew B) (revise U cell block) (revise U vortex net) := by
  refine ⟨w.distinct h,w.overlap h,w.boundaries h,?_,?_⟩
  · intro x hx y hy e
    have prev (x : V) (u : x ∈ unionCells (S ∪ T) (revise U cell block) \ (Z ∪ Y)) :
        x ∈ unionCells S cell \ Z := ⟨w.no_growth u.1,fun z => u.2 (.inl z)⟩
    rcases h.edges x (prev x hx) y (prev y hy) e with g|⟨i,u,v,g⟩
    · exact .inl (w.kept _ _ g)
    by_cases off : i ∈ U
    · rcases w.edges i off x ⟨u,fun z => hx.2 (.inr z)⟩ y ⟨v,fun z => hy.2 (.inr z)⟩ g
        with m|⟨j,s,t,g⟩
      · exact .inl m
      exact .inr ⟨index U n (.inr j),by rw [add,add]; exact ⟨s,t,g⟩⟩
    exact .inr ⟨index U n (.inl ⟨i,off⟩),by rw [old,old]; exact ⟨u,v,g⟩⟩
  intro C f
  rw [w.all_region] at f
  obtain ⟨sub,size,cl⟩ := h.holes C f
  have smaller : Structure.rim G (unionCells (S ∪ T) (revise U cell block)) C \ (Z ∪ Y) ⊆
      Structure.rim G (unionCells S cell) C \ Z :=
    fun _ t => ⟨⟨w.no_growth t.1.1,t.1.2⟩,fun z => t.2 (.inl z)⟩
  exact ⟨smaller.trans (sub.trans Set.subset_union_left),
    (Set.ncard_le_ncard smaller).trans size,
    fun _ m _ r ne => w.kept _ _ (cl (smaller m) (smaller r) ne)⟩

#print axioms old_region
#print axioms no_growth
#print axioms all_region
#print axioms transport

end Replacement
end System
end Surface
end GNRS.Depth
