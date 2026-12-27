import Proofs.Combinatorics.GNRSStripLevels

/-!
# Two search graphs in the same ambient graph

Intersect the graphs used at the two cuts. All steps at the
first collar survive at the second because their first endpoint
is outside the second core. The two gate societies also embed
in the new joint society.
-/

noncomputable section
namespace GNRS.Flat
open SimpleGraph Disc Set Strip

variable {V : Type*} [Fintype V] {G H P P' : SimpleGraph V}
    {Z K R J S D X Y : Set V} {D₀ : Column.Rotation P} {D₁ : Column.Rotation P'}
    {n d a c n' d' a' c' k r : ℕ} {U : Channel P n d} {T : Channel P' n' d'}
    {L L' : List V} {x y : V}


namespace ThreeCuts

variable {q q' : ℕ} {f : Fin k → Fin n} {g : Fin k → Fin n'}
    (b : ThreeCuts G Z K R D₀ U a c q)
    (b' : ThreeCuts G Z J S D₁ T a' c' q')


/-- Only steps with one endpoint in the collar need to be kept. -/
lemma preserve (step : ∀ ⦃x y⦄, x ∈ K → b.host.Adj x y → H.Adj x y) :
    U.Available H a (c+q) := by
  have v := b.available
  have pos := b.pos
  have depth := v.depth
  refine ⟨depth,?_,?_⟩
  · intro r lo hi
    have p := v.cycle r lo hi
    exact ⟨p.nd,p.long,fun _ _ e => step
      (b.nest.near r (by omega) (by omega) e.left).1 (p.edge e)⟩
  intro r lo hi i
  have p := v.line r lo hi i
  have cover := (U.departure_band (by omega : r < d) i).trans
    (b.nest.band_subset (by omega) (by omega))
  exact ⟨p.first,p.last,p.chain.imp_of_mem_imp
    (fun _ _ m _ e => step (cover m) e),p.nd⟩

theorem other (dis : Disjoint K J) (m : x ∈ K) (e : b.host.Adj x y) : b'.host.Adj x y := by
  have no : x ∉ b'.active.core := fun g => Set.disjoint_left.mp dis m g.1
  have s := b.high.envelope_sub b.nest b.mid (by have := b.pos; omega) (by omega) b.depth e
  exact b'.active.admitted b'.test (b'.active.outside_edge no s.1.1 s.2.1 s.2.2)

theorem both (dis : Disjoint K J) :
    U.Available (b.host ⊓ b'.host) a (c+q) ∧
    T.Available (b.host ⊓ b'.host) a' (c'+q') :=
  ⟨b.preserve (fun _ _ m e => ⟨e,b.other b' dis m e⟩),
    b'.preserve (fun _ _ m e => ⟨b'.other b dis.symm m e,e⟩)⟩

lemma early : b.gate.rest ⊓ b'.gate.rest ≤ b.host ⊓ b'.host :=
  inf_le_inf (b.advance.trans (b.active.admitted b.test))
    (b'.advance.trans (b'.active.admitted b'.test))

lemma enlarged : b.gate.society ∩ b'.gate.society ⊆ b.active.society ∩ b'.active.society :=
  Set.inter_subset_inter b.inside b'.inside

lemma departure (dis : Disjoint K J) :
    U.band a 1 ⊆ b.active.society ∩ b'.active.society :=
  Set.subset_inter b.launch_space ((b.nest.band_subset b.pos b.large).trans
    (b'.active.other dis))

theorem no_clique (no : Depth.Surface.NoBiclique G Z k) :
    ¬ Problem.Minor (completeGraph (Fin (k+k))) (b.host ⊓ b'.host) :=
  fun m => b.excludes no (m.injective_map id Function.injective_id (fun _ _ e => e.1))

#print axioms preserve
#print axioms other
#print axioms both
#print axioms early
#print axioms enlarged
#print axioms departure
#print axioms no_clique
end ThreeCuts
end GNRS.Flat
