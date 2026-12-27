import Proofs.Combinatorics.GNRSDepthParts

/-!
# Bags indexed by marked perimeter vertices

The lists of sites partition the port set. Pull the completed
panels back to the retained subtype. On each cell the occurrence
set of a vertex is the image of one interval in that cell's list,
with all successive pairs witnessed by corners of the flag map.
-/

noncomputable section
open scoped Classical
namespace GNRS.Depth
open SimpleGraph Vortex

universe u
variable {V : Type u}

variable {G : SimpleGraph V} {a g p k : ℕ}


namespace Patch
variable {P : Patch G a g p k} {i j : Fin P.q} {x y : V}


namespace Trim
variable (U : Trim P)


/-- A bag at a marked port is the unique panel indexed by it. -/
def bags (t : U.portSet) : Set U.main :=
  {x | ∃ i b, U.port (P.site i b) = t ∧ x.val ∈ U.panel i b}

theorem bags_at (i : Fin P.q) (b : Fin (P.n i)) :
    U.bags (U.port (P.site i b)) = Subtype.val ⁻¹' U.panel i b := by
  ext x
  refine ⟨?_,fun h => ⟨i,b,rfl,h⟩⟩
  rintro ⟨j,c,e,h⟩
  have eq := U.port.injective e
  have same : j = i := (P.owner j c).symm.trans ((congrArg P.π eq).trans (P.owner i b))
  subst j
  have bc := site_injective i eq
  subst c
  exact h

theorem port_at (t : U.portSet) : ∃ i b, U.port (P.site i b) = t := by
  obtain ⟨b,hb,_⟩ := P.exactSite (U.port.symm t)
  exact ⟨_,b,(congrArg U.port hb).trans (U.port.apply_symm_apply t)⟩

theorem site (t : U.portSet) : t.val ∈ U.bags t := by
  obtain ⟨i,b,rfl⟩ := U.port_at t
  exact ⟨i,b,rfl,U.sites i b⟩

theorem small [Finite V] (t : U.portSet) : (U.bags t).ncard ≤ 2*(k-1)+2 := by
  obtain ⟨i,b,rfl⟩ := U.port_at t
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective,U.bags_at]
  exact (Set.ncard_le_ncard (Set.image_preimage_subset _ _)).trans (U.width i b)

theorem extra (x y : U.main) (e : U.host.Adj x y)
    (off : ¬ (Steiner.internal U.ground U.ordinarySet).Adj x y) :
    ∃ t, x ∈ U.bags t ∧ y ∈ U.bags t := by
  rcases e.2 with base | ⟨i,b,xm,ym⟩
  · exact (off ⟨base,base.2.1,base.2.2⟩).elim
  exact ⟨_,⟨i,b,rfl,xm⟩,⟨i,b,rfl,ym⟩⟩

/-- Only the selected cell can contribute a bag containing x. -/
theorem occurrence_set (x : U.main) (hx : x.val ∈ U.live i) :
    {t | x ∈ U.bags t} =
      (fun b => U.port (P.site i b)) '' {b | x.val ∈ (U.part i).expanded b} := by
  ext t
  constructor
  · rintro ⟨j,b,rfl,hm⟩
    have same := unique hx.1 hm.1
    subst j
    exact ⟨b,hm.2,rfl⟩
  rintro ⟨b,hb,rfl⟩
  exact ⟨i,b,rfl,hx.1,hb⟩

theorem occurs [Finite V] (x : U.main) (which : x ∉ U.ordinarySet ∨ x ∈ U.portSet) :
    ((U.flags.old U.mark).induce {t | x ∈ U.bags t}).Connected := by
  obtain ⟨i,hi⟩ := U.indexed x.property which
  rw [U.occurrence_set x hi]
  let D := (U.part i).connectedBags (zero_lt_one.trans_le (le_max_left _ _))
  exact D.mapped (U.flags.old U.mark) (fun b => U.port (P.site i b)) (U.follows i) hi.2

/-- The connected core for a patch with at least one pole. -/
def core [Finite V] (hq : 0 < P.q) : Core U.host g p (2*(k-1)+2) where
  connected := U.connected
  F := U.ground
  Y := U.ordinarySet
  T := U.portSet
  q := P.q
  π := U.owner
  parts := U.parts hq
  poles := P.poles
  r := P.r
  D := U.flags
  genus := P.genus
  genus_le := P.genus_le
  euler := U.genus
  flag := U.mark
  pole := U.pole
  base := U.spoke
  bag := U.bags
  small := U.small
  site := U.site
  occurs := U.occurs
  extra := U.extra

#print axioms bags
#print axioms bags_at
#print axioms port_at
#print axioms site
#print axioms small
#print axioms extra
#print axioms occurrence_set
#print axioms occurs
#print axioms core

end Trim
end Patch
end GNRS.Depth
