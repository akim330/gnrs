import Proofs.Combinatorics.GNRSWidthChain

/-!
# Gluing assignments with threshold columns

A frozen slot can pass through many gluings between refreshes.
Its marked columns must stay nested with all the new threshold
columns, even at points not lying in the gluing interface. First
build a common sweep of the marked columns, then glue each side
to that sweep. The preserved traces include every previous row
correlation within each side.
-/

noncomputable section
open scoped Classical
namespace GNRS.Width
open Assembly Finset

variable {V : Type*} {I : Type} {X Y : Set V} {s : Finset I}
  {A B C : I → Law V} {L M N : Law V} {x y : V} {i : I}

variable [Fintype V] {U W : Set V}

/-- Sufficient compatibility for the marked-column gluing. The
marked sets cover the interface on both sides. -/
structure Joinable (X Y U W : Set V) (L M : Law V) : Prop where
  left : U ⊆ X
  right : W ⊆ Y
  overlap : X ∩ Y ⊆ U ∩ W
  trace : L.AgreeOn M (X ∩ Y)
  chainL : Chain L U
  chainR : Chain M W

/-- Result of gluing. -/
structure Joined (X Y U W : Set V) (L M N : Law V) : Prop where
  left : N.AgreeOn L X
  right : N.AgreeOn M Y
  chain : Chain N (U ∪ W)

/-- Every prescribed mass in the interval is simultaneously realized
by a chain, including the zero-total case. -/
theorem chain_of_masses {m : ℝ} (hm : 0 ≤ m) (u : V → ℝ)
    (bounds : ∀ x, 0 ≤ u x ∧ u x ≤ m) :
    ∃ N : Law V, Chain N Set.univ ∧ N.mass = m ∧ ∀ x, N.oneMass x = u x := by
  obtain ⟨N, sweep⟩ := Law.exists_sweep (fun x => u x - m/2) (show 0 ≤ m/2 by positivity)
    (by intro x; constructor <;> linarith only [(bounds x).1, (bounds x).2])
  refine ⟨N, sweep_chain sweep _, ?_, ?_⟩
  · rw [sweep.mass, add_halves]
  · intro x
    rw [sweep.oneMass]
    ring

/-- Realize both sets of marked columns in one chain before attaching
the remaining rows. -/
theorem Joinable.middle (h : Joinable X Y U W L M) :
    ∃ N : Law V, Chain N (U ∪ W) ∧ N.AgreeOn L U ∧ N.AgreeOn M W := by
  let u (x : V) := if x ∈ U then L.oneMass x else M.oneMass x
  have bounds (x : V) : 0 ≤ u x ∧ u x ≤ L.mass := by
    unfold u
    split
    · exact one_bounds L _
    · rw [h.trace.mass]
      exact one_bounds M _
  obtain ⟨N, chain, mass, levels⟩ := chain_of_masses L.mass_nonneg u bounds
  refine ⟨N, chain.mono (Set.subset_univ _), ?_, ?_⟩
  · apply (chain.mono (Set.subset_univ U)).agree h.chainL mass
    intro x hx
    rw [levels, show u x = _ from ite_eq_left hx]
  · apply (chain.mono (Set.subset_univ W)).agree h.chainR (mass.trans h.trace.mass)
    intro x hx
    rw [levels]
    unfold u
    split
    · rename_i hu
      exact h.trace.oneMass ⟨h.left hu, h.right hx⟩
    · rfl

theorem Joinable.exists (h : Joinable X Y U W L M) :
    ∃ N, Joined X Y U W L M N := by
  obtain ⟨S, chain, sl, sr⟩ := h.middle
  have zl : S.AgreeOn L ((U ∪ W) ∩ X) := by
    apply sl.mono
    rintro x ⟨hx | hx, hX⟩
    · exact hx
    · exact (h.overlap ⟨hX, h.right hx⟩).1
  obtain ⟨Z, zs, zL⟩ := zl.glue
  have zr : Z.AgreeOn M (((U ∪ W) ∪ X) ∩ Y) := by
    have sub : ((U ∪ W) ∪ X) ∩ Y ⊆ W := by
      rintro x ⟨(hx | hx) | hx, hY⟩
      · exact (h.overlap ⟨h.left hx, hY⟩).2
      · exact hx
      · exact (h.overlap ⟨hx, hY⟩).2
    exact ((zs.mono Set.subset_union_right).trans sr).mono sub
  obtain ⟨N, nz, nm⟩ := zr.glue
  refine ⟨N, (nz.mono Set.subset_union_right).trans zL, nm, ?_⟩
  exact chain.transfer ((nz.mono Set.subset_union_left).trans zs) (Set.Subset.refl _)

/-- The deterministic choice reads only this slot on the two sides. -/
def join (X Y U W : Set V) (L M : Law V) : Law V :=
  if h : Joinable X Y U W L M then Classical.choose h.exists else L

theorem Joinable.spec (h : Joinable X Y U W L M) :
    Joined X Y U W L M (join X Y U W L M) := by
  rw [join, dite_eq_left h]
  exact Classical.choose_spec h.exists

#print axioms Joinable
#print axioms Joined
#print axioms chain_of_masses
#print axioms Joinable.middle
#print axioms Joinable.exists
#print axioms Joinable.spec

end GNRS.Width
