import Proofs.Combinatorics.GNRSDepthHabitLift

/-!
# Central pieces directly on the original vertex type

Enlarge the graph by isolated labels, construct the cellular
center there and restrict along the original injection. The
quantitative adhesion and width estimates are unchanged. Each
removed component is identified in the original graph as either
a residual hole or part of a single vortex interior.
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

namespace Surface.Habitat
variable (H : Habitat G k Z A cell vortex)

variable (apices : Z.ncard ≤ a) (poles : q ≤ max 1 p) (genus : g ≤ m)

/-- Use the given hole orders in the capped drawing. -/
def lifted [Finite V] (D : A.Capping) : Depth.Patch (G.map A.incl) a m p k where
  toCap := D.cap H.orders poles genus
  Z := A.incl '' Z
  apices := by rw [Set.ncard_image_of_injective _ A.incl.injective]; exact apices
  cell := A.cells cell
  vortex i := (vortex i).map A.incl
  disjoint := H.apart
  ports := H.port
  meets := H.contact
  depth i := (H.depth i).map A.incl
  edges := H.lifted_edges
  holes := H.lifted_holes

include H apices poles genus

/-- No auxiliary vertices occur in the conclusion. The witnesses
to admissibility may contain additional labeled polygon vertices. -/
theorem center [Finite V] :
    ∃ (B : Set V) (F : SimpleGraph V), S ∪ Z ⊆ B ∧
      Admissible a m p (2*(k-1)+2) B F ∧
      (∀ x ∈ B, ∀ y ∈ B, G.Adj x y → F.Adj x y) ∧
      ∀ C, Flap G Set.univ B C → F.IsClique (Structure.rim G B C) ∧
        (Structure.rim G B C).ncard ≤ a + max 3 (2*(k-1)+1) ∧
        (Flap G Set.univ (unionCells S cell ∪ Z) C ∨ ∃ i, C ⊆ cell i \ S) := by
  let _ := A.finite
  let _ := Fintype.ofFinite A.W
  obtain ⟨D⟩ := A.capping H.orders
  obtain ⟨B,F,keep,ok,edges,joins⟩ := (H.lifted apices poles genus D).center
  change A.base ∪ A.incl '' Z ⊆ B at keep
  refine ⟨A.incl ⁻¹' B,F.comap A.incl,?_,Transport.good ok A.incl,?_,?_⟩
  · rintro x (h|h)
    · exact keep (.inl ((A.exact x).mpr h))
    exact keep (.inr ⟨x,h,rfl⟩)
  · intro x hx y hy e
    exact edges _ hx _ hy (map_adj_apply.mpr e)
  intro C f
  obtain ⟨cl,size,loc⟩ := joins _ (Transport.flap f)
  rw [Transport.adhesion] at cl size
  rw [Set.ncard_image_of_injective _ A.incl.injective] at size
  refine ⟨Transport.clique cl,size,?_⟩
  rcases loc with h|⟨i,m⟩
  · change Flap (G.map A.incl) Set.univ
      (unionCells A.base (A.cells cell) ∪ A.incl '' Z) (A.incl '' C) at h
    exact .inl (by rw [← A.pull_all cell Z]; exact Transport.reflect h)
  refine .inr ⟨i,?_⟩
  intro x hx
  obtain ⟨⟨y,hy,e⟩,off⟩ := m (Set.mem_image_of_mem A.incl hx)
  exact ⟨A.incl.injective e ▸ hy,fun h => off ((A.exact x).mpr h)⟩

#print axioms lifted
#print axioms center

end Surface.Habitat
end GNRS.Depth
