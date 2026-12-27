import Proofs.Combinatorics.GNRSDepthHost

/-!
# Connectivity of the retained host

Choose the first site as the representative of a pole. The
completed panels provide paths along the whole perimeter and from
every retained point to its panel's site. Replace each auxiliary
walk by a walk between these representatives. This argument does
not require a connected ordinary base, or even a single pole.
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


/-- The retained vertex at a specific site. -/
def point (i : Fin P.q) (j : Fin (P.n i)) : U.main :=
  (U.port (P.site i j)).val

/-- Represent each pole by its first site. -/
def image : P.Y ⊕ Fin P.q → U.main
  | .inl x => (U.ord x).val
  | .inr i => U.point i ⟨0,P.positive i⟩

theorem within {x y : U.main} {b : Fin (P.n i)}
    (hx : x.val ∈ U.panel i b) (hy : y.val ∈ U.panel i b) : U.host.Reachable x y := by
  by_cases eq : x = y
  · exact eq ▸ Reachable.rfl
  exact Adj.reachable (U.clique i b hx hy (fun h => eq (Subtype.ext h)))

/-- Consecutive panels overlap at the next site. -/
theorem along (i : Fin P.q) (j : Fin (P.n i)) :
    U.host.Reachable (U.image (.inr i)) (U.point i j) := by
  by_cases hz : j.val = 0
  · have eq : j = ⟨0,P.positive i⟩ := Fin.ext hz
    subst j
    exact .rfl
  let b : Fin (P.n i) := ⟨j.val-1,by omega⟩
  have eq : b.val + 1 = j.val := by change j.val - 1 + 1 = j.val; omega
  exact (along i b).trans (U.within (U.sites i b) (U.following i b j eq))
termination_by j.val
decreasing_by exact Nat.lt_of_succ_le eq.le

theorem along_spoke (x : P.Y) (i : Fin P.q)
    (e : (auxiliary P.F P.Y P.T P.π).Adj (.inl x) (.inr i)) :
    U.host.Reachable (U.image (.inr i)) (U.image (.inl x)) := by
  obtain ⟨hx,rfl⟩ := (auxiliary_spoke _ _).mp e
  let t : P.T := ⟨x,hx⟩
  obtain ⟨j,hj,_⟩ := P.exactSite t
  have eq : U.point (P.π t) j = U.image (.inl x) :=
    congrArg (fun z => (U.port z).val) hj
  rw [← eq]
  exact U.along _ _

theorem reach_edge {u v : P.Y ⊕ Fin P.q}
    (e : (auxiliary P.F P.Y P.T P.π).Adj u v) :
    U.host.Reachable (U.image u) (U.image v) := by
  rcases u with x | i <;> rcases v with y | j
  · exact Adj.reachable (U.base ⟨e,x.property,y.property⟩)
  · exact (U.along_spoke x j e).symm
  · exact U.along_spoke y i e.symm
  exact False.elim e

theorem reach_walk {u v : P.Y ⊕ Fin P.q}
    (w : (auxiliary P.F P.Y P.T P.π).Walk u v) :
    U.host.Reachable (U.image u) (U.image v) := by
  induction w with
  | nil => exact .rfl
  | cons e _ ih => exact (U.reach_edge e).trans ih

theorem reaches (x : U.main) :
    ∃ u, U.host.Reachable (U.image u) x := by
  rcases x.property with h | ⟨i,h⟩
  · exact ⟨.inl ⟨x,h⟩,.rfl⟩
  let b := (U.part i).slot x
  exact ⟨.inr i,(U.along i b).trans (U.within (U.sites i b) (U.cover h))⟩

theorem connected : U.host.Connected := by
  obtain ⟨o⟩ := P.connected.nonempty
  refine (connected_iff_exists_forall_reachable _).mpr ⟨U.image o,?_⟩
  intro x
  obtain ⟨u,hu⟩ := U.reaches x
  exact (U.reach_walk (P.connected.preconnected o u).some).trans hu

#print axioms point
#print axioms image
#print axioms within
#print axioms along
#print axioms along_spoke
#print axioms reach_edge
#print axioms reach_walk
#print axioms reaches
#print axioms connected

end Trim
end Patch
end GNRS.Depth
