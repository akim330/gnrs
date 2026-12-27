import Proofs.Combinatorics.GNRSDepthWiden

/-!
# Simultaneously trimming disjoint vortices

Work with ambient vertices throughout. In particular the local
vortex graph may have unrelated isolated vertices. Restrict each
family of bags to its own cell before forming the union. A point
on a cell and in the base belongs to that cell's prescribed rim.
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


/-- A cell identifier is determined by any one of its vertices. -/
theorem unique (hi : x ∈ P.cell i) (hj : x ∈ P.cell j) : i = j :=
  by_contra fun ne => Set.disjoint_left.mp (P.disjoint i j ne) hi hj

/-- All local choices, with a positive bound also in the vacuous
one-site case where the input bound may be zero. -/
structure Trim (P : Patch G a g p k) where
  part : ∀ i, Torso (P.vortex i) (fun j => (P.site i j : V)) (max 1 k)

theorem trim [Fintype V] (P : Patch G a g p k) : Nonempty (Trim P) := by
  have localTorso (i : Fin P.q) :
      Nonempty (Torso (P.vortex i) (fun j => (P.site i j : V)) (max 1 k)) := by
    apply Separable.decompose _ (P.positive i) (zero_lt_one.trans_le (le_max_left _ _))
    intro t pos small
    obtain ⟨A,B,h,order⟩ := (P.depth i).separable Grid.menger t pos small
    exact ⟨A,B,h,order.trans_le (le_max_right _ _)⟩
  exact ⟨⟨fun i => Classical.choice (localTorso i)⟩⟩


namespace Trim
variable (U : Trim P)


/-- Retained vertices of one cell. -/
def live (i : Fin P.q) := P.cell i ∩ (U.part i).T

/-- The retained part before adding the apices back. -/
def main := unionCells P.Y U.live

/-- Central bag after adding apices. -/
def center := U.main ∪ P.Z

/-- Trimmed bag at a site, enlarged by the next site for connectivity. -/
def panel (i : Fin P.q) (b : Fin (P.n i)) := P.cell i ∩ (U.part i).expanded b

theorem ordinary : P.Y ⊆ U.main := Set.subset_union_left

theorem sites (i : Fin P.q) (b : Fin (P.n i)) : (P.site i b : V) ∈ U.panel i b :=
  ⟨P.ports i b,(U.part i).original b ((U.part i).site b)⟩

theorem following (i : Fin P.q) (b c : Fin (P.n i)) (e : b.val + 1 = c.val) :
    (P.site i c : V) ∈ U.panel i b := by
  refine ⟨P.ports i c,?_⟩
  rw [← Torso.next_eq e]
  exact Set.mem_insert _ _

theorem panel_live (i : Fin P.q) (b : Fin (P.n i)) : U.panel i b ⊆ U.live i :=
  fun _ h => ⟨h.1,(U.part i).expanded_sub _ h.2⟩

theorem live_main (i : Fin P.q) : U.live i ⊆ U.main := fun _ h => .inr ⟨i,h⟩

theorem panel_main (i : Fin P.q) (b : Fin (P.n i)) : U.panel i b ⊆ U.main :=
  (U.panel_live i b).trans (U.live_main i)

theorem width [Finite V] (i : Fin P.q) (b : Fin (P.n i)) :
    (U.panel i b).ncard ≤ 2*(k-1)+2 := by
  have h := (U.part i).expanded_small b
  exact (Set.ncard_inter_le_ncard_right _ _).trans (h.trans (by omega))

theorem main_cells : U.main ⊆ unionCells P.Y P.cell := by
  rintro x (h | ⟨i,h⟩)
  · exact .inl h
  · exact .inr ⟨i,h.1⟩

theorem live_iff (hx : x ∈ P.cell i) : x ∈ U.main ↔ x ∈ U.live i := by
  refine ⟨?_,fun h => U.live_main i h⟩
  rintro (hy | ⟨j,h⟩)
  · obtain ⟨b,rfl⟩ := P.meets i x hx hy
    exact U.panel_live i b (U.sites i b)
  · exact (unique hx h.1).symm ▸ h

theorem indexed (hx : x ∈ U.main) (which : x ∉ P.Y ∨ x ∈ P.T) : ∃ i, x ∈ U.live i := by
  rcases hx with hy | cells
  · let t : P.T := ⟨x,which.resolve_left (not_not.mpr hy)⟩
    obtain ⟨b,hb,_⟩ := P.exactSite t
    have mem := U.panel_live _ _ (U.sites (P.π t) b)
    rw [hb] at mem
    exact ⟨_,mem⟩
  exact cells

theorem cover (hx : x ∈ U.live i) : x ∈ U.panel i ((U.part i).slot x) :=
  ⟨hx.1, (U.part i).original _ ((U.part i).cover x hx.2)⟩

#print axioms unique
#print axioms Trim
#print axioms trim
#print axioms live
#print axioms main
#print axioms center
#print axioms panel
#print axioms ordinary
#print axioms sites
#print axioms following
#print axioms panel_live
#print axioms live_main
#print axioms panel_main
#print axioms width
#print axioms main_cells
#print axioms live_iff
#print axioms indexed
#print axioms cover

end Trim
end Patch
end GNRS.Depth
