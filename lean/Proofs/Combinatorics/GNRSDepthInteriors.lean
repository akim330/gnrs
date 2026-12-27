import Proofs.Combinatorics.GNRSDepthHoles

/-!
# No new flap crosses cell boundaries

An interior vertex is incident in the non-apex patch only with
edges of its own vortex. Propagate both that vortex index and
the local bag index across the entire flap. Its rim lies in the
original trimmed bag together with the apices. The extra site used
to connect the panels thus costs nothing at an adhesion.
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

open Structure
variable {C : Set V}


/-- On an omitted interior vertex the edge cover is unambiguous. -/
theorem interior_edge (hx : x ∈ P.cell i) (off : x ∉ U.center)
    (hy : y ∈ unionCells P.Y P.cell \ P.Z) (e : G.Adj x y) :
    y ∈ P.cell i ∧ (P.vortex i).Adj x y := by
  have sub : x ∈ unionCells P.Y P.cell \ P.Z :=
    ⟨.inr ⟨i,hx⟩,fun m => off (.inr m)⟩
  rcases P.edges x sub y hy e with h | ⟨j,xj,yj,h⟩
  · exact (off (U.retained (.inl h.1))).elim
  have eq := unique hx xj
  subst j
  exact ⟨yj,h⟩

theorem exterior (hx : x ∈ P.cell i) (off : x ∉ U.center) :
    x ∉ (U.part i).T := fun h => off (.inl (U.live_main i ⟨hx,h⟩))

/-- All the vertices of the new flap have the same local index. -/
theorem locate (h : Flap G Set.univ U.center C) (sub : C ⊆ unionCells P.Y P.cell) :
    ∃ i b, C ⊆ P.cell i \ P.Y ∧ ∀ x ∈ C, (U.part i).slot x = b := by
  have off (x : V) (hx : x ∈ C) : x ∉ P.Y := fun m => (h.sub hx).2 (U.retained (.inl m))
  obtain ⟨x,hx⟩ := h.nonempty
  obtain ⟨i,xi⟩ := (sub hx).resolve_left (off x hx)
  let pred (z : V) := z ∈ P.cell i ∧ (U.part i).slot z = (U.part i).slot x
  have step (u : V) (hu : u ∈ C) (pu : pred u) (v : V) (hv : v ∈ C) (e : G.Adj u v) :
      pred v := by
    obtain ⟨vi,ev⟩ := U.interior_edge pu.1 (h.sub hu).2
      ⟨sub hv,fun m => (h.sub hv).2 (.inr m)⟩ e
    have eq := (U.part i).same (U.exterior pu.1 (h.sub hu).2) (U.exterior vi (h.sub hv).2) ev
    exact ⟨vi,eq.symm.trans pu.2⟩
  have all (y : V) (hy : y ∈ C) : pred y := propagate h.conn pred step hx hy ⟨xi,rfl⟩
  exact ⟨i,_,fun y hy => ⟨(all y hy).1,off y hy⟩,fun y hy => (all y hy).2⟩

theorem interior_bound [Finite V] (h : Flap G Set.univ U.center C)
    (sub : C ⊆ unionCells P.Y P.cell) :
    U.graph.IsClique (rim G U.center C) ∧
    (rim G U.center C).ncard ≤ a + (2*(k-1)+1) ∧ ∃ i, C ⊆ P.cell i \ P.Y := by
  obtain ⟨i,b,inside,loc⟩ := U.locate h sub
  let A := P.cell i ∩ (U.part i).bag b
  have bound : rim G U.center C ⊆ A ∪ P.Z := by
    rintro y ⟨hy,x,hx,e⟩
    by_cases hz : y ∈ P.Z
    · exact .inr hz
    have ym := hy.resolve_right hz
    have xi := (inside hx).1
    obtain ⟨yi,ev⟩ := U.interior_edge xi (h.sub hx).2 ⟨U.main_cells ym,hz⟩ e.symm
    have hit := (U.part i).attach (U.exterior xi (h.sub hx).2) ((U.live_iff yi).mp ym).2 ev
    rw [loc x hx] at hit
    exact .inl ⟨yi,hit⟩
  have small : A.ncard ≤ 2*(k-1)+1 := by
    have hb := (U.part i).small b
    exact (Set.ncard_inter_le_ncard_right _ _).trans (hb.trans (by omega))
  have clique : U.network.IsClique A :=
    fun _ hx _ hy => U.clique i b ⟨hx.1,(U.part i).original _ hx.2⟩
      ⟨hy.1,(U.part i).original _ hy.2⟩
  refine ⟨fill_clique clique bound,?_,i,inside⟩
  exact (Set.ncard_le_ncard bound).trans ((Set.ncard_union_le _ _).trans
    ((Nat.add_le_add small P.apices).trans_eq (Nat.add_comm _ _)))

/-- The two sources of flaps, with the uniform bound to use at every child. -/
theorem flaps [Finite V] (C : Set V) (h : Flap G Set.univ U.center C) :
    U.graph.IsClique (rim G U.center C) ∧
    (rim G U.center C).ncard ≤ a + max 3 (2*(k-1)+1) ∧
    (Flap G Set.univ (unionCells P.Y P.cell ∪ P.Z) C ∨ ∃ i, C ⊆ P.cell i \ P.Y) := by
  rcases U.classify h with hole | inner
  · obtain ⟨clique,small⟩ := U.hole_bound hole
    exact ⟨clique,small.trans (Nat.add_le_add_left (le_max_left _ _) _),.inl hole⟩
  obtain ⟨clique,small,atCell⟩ := U.interior_bound h inner
  exact ⟨clique,small.trans (Nat.add_le_add_left (le_max_right _ _) _),.inr atCell⟩

#print axioms interior_edge
#print axioms exterior
#print axioms locate
#print axioms interior_bound
#print axioms flaps

end Trim
end Patch
end GNRS.Depth
