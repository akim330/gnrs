module

public import Proofs.Combinatorics.GNRSFlagMinor
public import Proofs.Combinatorics.GNRSVortexGamma
public import Proofs.Combinatorics.GNRSSteinerScattering

/-!
# The residual base of the pruned map excludes both obstructions

Each ordinary vertex left after the deletion has its own location
in the complement. The ambient vertex type of the base also has
the surviving interior vertices of the vortices. These are isolated
in the base, so use an arbitrary location for them.
-/

@[expose] public section

noncomputable section
open scoped Classical
namespace GNRS.Vortex
open SimpleGraph Sum Steiner

variable {V P I : Type*} [Fintype V] [Finite P] [Finite I] [Nonempty I]
  {G F : SimpleGraph V} {Y T : Set V} {l : V → V → ℝ} {π : T → P}

namespace Forest
variable (A : Forest G F Y T l) (D : FlagMap (auxiliary F Y T π) I)
  {B : SimpleGraph (Y ⊕ P)} {J : Set (Sym2 (Y ⊕ P))} {L : List I}

local notation "U" => A.keep π B J
local notation "R" => A.gamma π B J
local notation "Z" => A.cut (A.keep π B J)

/-- The tree and ordered cotree suffice for the two exclusions. -/
theorem gamma_excluded (ho : (A.poles π).graph ≤ B) (hb : B ≤ auxiliary F Y T π)
    (ht : B.IsTree) (hj : J ⊆ (auxiliary F Y T π).edgeSet \ B.edgeSet)
    (joins : D.Joins ∅ L) (eq : D.selected L = (auxiliary F Y T π).edgeSet \ (B.edgeSet ∪ J))
    (all : ∀ i j, D.dual (D.selected L) i j) :
    Trace.TwoExcluded ((internal F Y).induce Zᶜ) := by
  have gc := ht.connected.mono hb
  obtain ⟨plane,place⟩ := A.gamma_data D ho hb ht hj joins eq all
  obtain ⟨o⟩ := ‹Nonempty I›
  choose rep hrep using D.tail_surjective gc
  let index (x : ↥(Zᶜ)) := if hx : x.val ∈ Y then rep (inl ⟨x.val,hx⟩) else o
  have ordinary (x : ↥(Zᶜ)) (hx : x.val ∈ Y) : D.tail (index x) = inl ⟨x.val,hx⟩ := by
    rw [show index x = rep (inl ⟨x.val,hx⟩) from dite_eq_left hx,hrep]
  suffices Nonempty (D.Located R ((internal F Y).induce Zᶜ)) by
    obtain ⟨M⟩ := this
    exact M.excluded gc
  refine ⟨⟨plane,fun x => D.place R (index x),?_,?_⟩⟩
  · intro x hx y hy same
    obtain ⟨_,ex⟩ := ((internal F Y).induce Zᶜ).mem_support.mp hx
    obtain ⟨_,ey⟩ := ((internal F Y).induce Zᶜ).mem_support.mp hy
    have h := (place _ _).mp same
    rw [ordinary _ ex.2.1,ordinary _ ey.2.1] at h
    rcases h with e | ⟨h,_⟩
    · exact Subtype.ext (congrArg (@Subtype.val V (· ∈ Y)) (Sum.inl.inj e))
    · exact (x.property h).elim
  · intro x y e
    obtain ⟨i,ei,ej⟩ := D.onto _ _ ((auxiliary_ordinary ⟨x.val,e.2.1⟩ ⟨y.val,e.2.2⟩).mpr e.1)
    exact ⟨i,plane.based (ei.trans (ordinary x e.2.1).symm),
      plane.based (ej.trans (ordinary y e.2.2).symm)⟩

end Forest
end GNRS.Vortex
