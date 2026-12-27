import Proofs.Combinatorics.GNRSVortexMetric

/-!
# Reinstalling the vortex without increasing terminal stretch

For `lem:sphere` in §11 of `Papers/gnrs-article.tex`, fix a target
terminal. Patch the extended scalar distance functions of all base
components. Each base edge has its local Lipschitz bound, and every
remaining edge joins two terminals and already survives in the
reinstalled graph. This controls the potential on every ambient walk,
including walks alternating arbitrarily often between the two parts.
The reverse inequality follows from ambient distances on all edges.
-/

noncomputable section
open scoped Classical
namespace GNRS.Vortex.Base
open SimpleGraph Problem Steiner

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {Z : Set V} {l : V → V → ℝ}
  {B : ℝ} {q : Labels F Z} (D : Base G Z F) (gc : G.Connected)
  (hl : Lengths G l) (H : OnComponents l B q) (hb : 1 ≤ B)

include D gc hl hb

omit gc in
/-- The patched potential is Lipschitz across base edges. Both
endpoints are evaluated in exactly the same connected component. -/
lemma patch_edge (u : ∀ C : F.ConnectedComponent, C.supp → ℝ)
    (hu : ∀ C x y, |u C x - u C y| ≤ B * intrinsic l C x y)
    {x y : V} (e : F.Adj x y) : patch F u x - patch F u y ≤ B * l x y := by
  let C := F.connectedComponentMk x
  let a : C.supp := ⟨x, rfl⟩
  let b : C.supp := ⟨y, ConnectedComponent.sound e.symm.reachable⟩
  change patch F u a - patch F u b ≤ _
  rw [patch_at, patch_at]
  have h := (D.lengths hl C).dist_le_edge C.connected_toSimpleGraph
    (show (F.induce C.supp).Adj a b from e)
  exact (le_abs_self _).trans ((hu C a b).trans
    (mul_le_mul_of_nonneg_left h (zero_le_one.trans hb)))

include H

/-- On a reinstalled edge the terminal distance is at most its old
edge length. The potential is the exact distance to the target here. -/
lemma terminal_edge (b x y : Z) (e : G.Adj x y) :
    restored G l (label q) x b - restored G l (label q) y b ≤ B * l x y := by
  have hc := (D.labeled H.labeled).connected gc
  have hm := quotient_lengths gc hl (label q)
  have he : (quotient G (label q)).Adj x y :=
    ⟨fun h => e.ne (congrArg Subtype.val h), x, y, H.fixes x, H.fixes y, e⟩
  have ht := hm.triangle hc x y b
  apply le_trans (b := restored G l (label q) x y)
  · unfold restored
    linarith only [ht]
  exact ((hm.dist_le_edge hc he).trans (hl.dist_le_edge gc e)).trans
    (le_mul_of_one_le_left (hl.pos _ _ e).le hb)

/-- For each target, one potential witnesses all the upper bounds
with that target simultaneously. -/
theorem potential (b : Z) :
    ∃ u : V → ℝ, (∀ z : Z, u z = restored G l (label q) z b) ∧
      ∀ x y, G.Adj x y → u x - u y ≤ B * l x y := by
  choose u he hu using D.component_potential gc hl H hb b
  have fixed (z : Z) : patch F u z = restored G l (label q) z b :=
    he (F.connectedComponentMk z) ⟨⟨z, rfl⟩, z.property⟩
  refine ⟨patch F u, fixed, ?_⟩
  intro x y e
  rcases D.cover x y e with hf | ⟨hx, hy⟩
  · exact D.patch_edge hl hb u hu hf
  · let z : Z := ⟨x, hx⟩
    let w : Z := ⟨y, hy⟩
    change patch F u z - patch F u w ≤ _
    rw [fixed, fixed]
    exact D.terminal_edge gc hl H hb b z w e

/-- The metric upper bound follows by dividing the potential by the
positive stretch and applying the edge criterion in the full host. -/
theorem upper (a b : Z) : restored G l (label q) a b ≤ B * distance G l a b := by
  have hp := zero_lt_one.trans_le hb
  obtain ⟨u, he, hu⟩ := D.potential gc hl H hb b
  have h : (u a - u b) / B ≤ distance G l a b := by
    apply hl.of_edges gc (D := fun x y => (u x - u y) / B)
    · intro x
      rw [sub_self, zero_div]
    · intro x y z
      rw [← add_div, sub_add_sub_cancel]
    · intro x y e
      rw [div_le_iff₀ hp, mul_comm]
      exact hu x y e
  have hc := (D.labeled H.labeled).connected gc
  have hz : restored G l (label q) b b = 0 :=
    (quotient_lengths gc hl (label q)).dist_zero hc _
  rw [he, he, hz, sub_zero, div_le_iff₀ hp, mul_comm] at h
  exact h

/-- All conclusions of a connected terminal contraction now hold
on the original graph. Its base-only quotient remains explicitly
available for constructing bags. -/
theorem reinstalled : Reinstalled G Z F l B (label q) := by
  have ha := H.labeled
  have hm := D.labeled ha
  refine ⟨ha, ?_, D.reinstall_eq ha⟩
  exact ⟨H.fixes, hm.fiber, hm.minor, hm.connected gc, quotient_lengths gc hl _,
    fun a b => ⟨hm.lower gc hl a b, D.upper gc hl H hb a b⟩⟩

omit H in
/-- Component contractions may be chosen independently. -/
theorem install
    (source : ∀ C : F.ConnectedComponent, ∃ f : C.supp → terminals Z C,
      Contracts (F.induce C.supp) (fun x y : C.supp => l x y) (terminals Z C) B f) :
    ∃ f : V → Z, Reinstalled G Z F l B f := by
  choose f hf using source
  exact ⟨label f, D.reinstalled gc hl hf hb⟩

#print axioms patch_edge
#print axioms terminal_edge
#print axioms potential
#print axioms upper
#print axioms reinstalled
#print axioms install

end GNRS.Vortex.Base
