import Proofs.Combinatorics.GNRSDepthRerim

/-!
# Replacing one society by its bounded-depth part

Disjointness of the cells implies that every other cell retains
its exact overlap with the enlarged surface. No extra separation
of their edges inside the surface is needed.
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

namespace Pending
variable (ps : Pending k D cell vortex (insert i U))
  (B : Ear.Assembled (vortex i) k (cell i) (D.focus i))

/-- Restore the unchanged ordering of the family of holes. -/
def restore : Surface B.base (Set.range (update L i B.rim)) d :=
  B.surf.reindex (replace_eq L i B.rim)

theorem shrink (j : Fin q) : update cell i B.cell j ⊆ cell j := by
  by_cases e : j = i
  · subst j
    rw [update_self]
    exact B.sub
  rw [update_of_ne e]

theorem region : unionCells B.base (update cell i B.cell) = unionCells S cell := by
  ext x
  constructor
  · rintro (b|⟨j,m⟩)
    · exact (B.cover.subset (.inl b)).imp_right (fun h => ⟨i,h⟩)
    exact .inr ⟨j,shrink B j m⟩
  rintro (h|⟨j,m⟩)
  · exact .inl (B.old h)
  by_cases e : j = i
  · subst j
    exact (B.cover.superset (.inr m)).imp_right (fun h => ⟨i,by rwa [update_self]⟩)
  exact .inr ⟨j,by rwa [update_of_ne e]⟩

theorem preserve (j : Fin q) (hx : x ∈ cell j) (hy : y ∈ cell j)
    (e : (vortex j).Adj x y) :
    (restore B).Edge x y ∨ x ∈ update cell i B.cell j ∧ y ∈ update cell i B.cell j := by
  by_cases eq : j = i
  · subst j
    rw [update_self]
    exact B.edges _ hx _ hy e
  rw [update_of_ne eq]
  exact .inr ⟨hx,hy⟩

include ps

theorem meet_after (j : Fin q) :
    B.base ∩ update cell i B.cell j = nodes (update L i B.rim j) := by
  by_cases eq : j = i
  · subst j
    rw [update_self,update_self]
    exact B.meet
  rw [update_of_ne eq,update_of_ne eq,← ps.meet j]
  ext x
  exact ⟨fun ⟨m,h⟩ => ⟨(B.cover.subset (.inl m)).resolve_right
    (Set.disjoint_left.mp (ps.apart j i eq) h),h⟩,
    fun ⟨m,h⟩ => ⟨B.old m,h⟩⟩

theorem after (free : i ∉ U) :
    Pending k (restore B) (update cell i B.cell) vortex U := by
  refine ⟨fun j l h => (ps.apart j l h).mono (shrink B j) (shrink B l),ps.meet_after B,?_,?_⟩
  · intro j h
    have ne : j ≠ i := fun e => free (e ▸ h)
    rw [update_of_ne ne,update_of_ne ne]
    exact ps.fresh j (.inr h)
  intro j h
  by_cases eq : j = i
  · subst j
    rw [update_self,update_self]
    exact ⟨B.nd,B.long,B.depth⟩
  rw [update_of_ne eq,update_of_ne eq]
  exact ps.done j (fun m => eq (m.resolve_right h))

#print axioms restore
#print axioms shrink
#print axioms region
#print axioms preserve
#print axioms meet_after
#print axioms after

end Pending
end Surface
end GNRS.Depth
