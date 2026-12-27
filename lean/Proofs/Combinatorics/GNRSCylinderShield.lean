import Proofs.Combinatorics.GNRSCylinderHalo

/-!
# Separating layers and real radial edges

A connected set reaching the old perimeter and missing a whole
circuit cannot enter its core. For two successively nested circuits
this puts the entire set strictly outside the second one as well.
-/

noncomputable section
open scoped Classical
namespace GNRS.Flat
open SimpleGraph Disc Set Round Depth

variable {V : Type*} {n p d t a : ℕ} {G H P : SimpleGraph V} {D K S C Z R : Set V}
  {f : Fin p → V} {x y z : V} {i j k : Fin n} {r s : ℕ}
  {F : Set (List V)}

variable [Fintype V] {D₀ : Column.Rotation P} {L : List V} {σ : ℤ}

namespace Halo

variable (h : Halo G Z K R D₀ L) {B O : List V}

lemma circuit : Circuit h.rest L :=
  ⟨h.cycle.nd,h.cycle.long,fun _ _ e =>
    h.rest_of_bank (h.near (h.rim e.left)) ⟨h.cycle.edge e,.inl (.inl e)⟩⟩

lemma shore_disjoint : Disjoint h.core (far K R) :=
  Set.disjoint_left.mpr fun _ m bad => bad (h.near m)

/-- Crossing a core boundary off the exceptions needs a rim vertex. -/
lemma block (c : (H.induce C).Connected) (start : (C ∩ far K R).Nonempty)
    (clear : ∀ ⦃x y⦄, H.Adj x y → G.Adj x y ∧ x ∉ Z)
    (off : Disjoint (nodes L) C) : C ⊆ h.coreᶜ := by
  obtain ⟨z,hz,hf⟩ := start
  intro x m
  refine Disc.propagate (P := fun v => v ∉ h.core) c hz
    (fun a => Set.disjoint_left.mp h.shore_disjoint a hf) ?_ m
  intro u _ v hv e ih deep
  have a := fun a : v ∈ L => Set.disjoint_left.mp off a hv
  exact ih (h.disk.closed v deep (fun q => a (List.mem_iff_get.mpr q))
    u (clear e).2 (clear e).1.symm).1

lemma shield (l : Halo G Z K R D₀ B) (a : Halo G Z K R D₀ O)
    (behind : nodes O ⊆ l.core) (c : (h.rest.induce C).Connected)
    (start : (C ∩ far K R).Nonempty) (off : Disjoint (nodes B) C) : C ⊆ a.coreᶜ := by
  have clear : ∀ ⦃x y⦄, h.rest.Adj x y → G.Adj x y ∧ x ∉ Z :=
    fun _ _ e => ⟨e.1.1,e.2.1⟩
  have front := l.block c start clear off
  exact a.block c start clear (Set.disjoint_left.mpr fun _ m u => front u (behind m))

/-- Edges off the new rim and before the old frontier are real,
even if they touch the new rim. -/
lemma use {A : Set V} (side : Drum.AtSide h.index A h.sign) (sub : A ⊆ K \ R)
    (hx : x ∈ A) (e : P.Adj x y) : h.rest.Adj x y :=
  h.rest_of_bank (sub hx) (side.edge hx e)

lemma free {A : Set V} (side : Drum.AtSide h.index A h.sign) : A ⊆ h.coreᶜ := by
  intro x m q
  obtain ⟨off,t⟩ := side x m
  have := q.2.resolve_left off
  have := h.nz
  omega

/-- Usable edges can be chosen after establishing the separation
statement for the whole remainder. -/
theorem band (sub : H ≤ h.rest) (away : ∀ ⦃x y⦄, H.Adj x y → x ∉ far K R) :
    Route.Band h.rest H (far K R) L.get :=
  h.frontier.band h.disk.distinct
    (fun _ m => m (h.near (h.rim (List.get_mem _ _)))) sub away
    (h.index.no_cross h.cycle h.nz)

#print axioms circuit
#print axioms shore_disjoint
#print axioms block
#print axioms shield
#print axioms use
#print axioms free
#print axioms band

end Halo
end GNRS.Flat
