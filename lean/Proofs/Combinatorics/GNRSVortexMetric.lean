import Proofs.Combinatorics.GNRSVortexLabels
import Proofs.Combinatorics.GNRSHereditary
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# The terminal estimate on one base component

Give every edge of the reinstalled graph the original *ambient*
distance of its endpoints. This is no larger than its former weight
in any base quotient. For each fixed target terminal, distance to
that target in the reinstalled graph is therefore `B`-Lipschitz
on the terminals of any one base component for its intrinsic metric.
Extend these scalar functions using Mathlib's
`LipschitzOnWith.extend_real`.
-/

noncomputable section
open scoped Classical
namespace GNRS.Vortex
open SimpleGraph Problem Steiner

variable {V : Type*} {G F : SimpleGraph V} {Z : Set V} {l : V → V → ℝ}
  {B : ℝ} {q : Labels F Z}

/-- Intrinsic metric on one connected base component with the
inherited edge weights. -/
abbrev intrinsic (l : V → V → ℝ) (C : F.ConnectedComponent) :=
  distance (F.induce C.supp) (fun x y : C.supp => l x y)

/-- Distance on the reinstalled graph. All weights use the original
host metric on the terminal endpoints. -/
abbrev restored (G : SimpleGraph V) (l : V → V → ℝ) (f : V → Z) :=
  distance (quotient G f) (weight G l Z)

namespace Base

variable [Fintype V] (D : Base G Z F) (gc : G.Connected) (hl : Lengths G l)
  (H : OnComponents l B q)
include D gc hl

/-- A walk inside the base component is also an ambient walk. -/
lemma ambient_le (C : F.ConnectedComponent) (x y : C.supp) :
    distance G l x y ≤ intrinsic l C x y :=
  (D.lengths hl C).of_edges C.connected_toSimpleGraph
    (D := fun x y : C.supp => distance G l x y)
    (fun _ => hl.dist_zero gc _) (fun _ _ _ => hl.triangle gc _ _ _)
    (fun _ _ e => hl.dist_le_edge gc (D.sub e)) x y

include H

/-- The component quotient still has all its edges after gluing.
Comparing each with its new weight and then using the contraction
bound gives the terminal stretch inside the component. -/
theorem component_bound (C : F.ConnectedComponent) (x y : terminals Z C) :
    restored G l (label q) (name x) (name y) ≤ B * intrinsic l C x y := by
  have hc := (D.labeled H.labeled).connected gc
  have hm := quotient_lengths gc hl (label q)
  refine le_trans ?_ ((H C).bounds x y).2
  apply (H C).lengths.of_edges (H C).connected
    (D := fun x y : terminals Z C => restored G l (label q) (name x) (name y))
    (fun _ => hm.dist_zero hc _) (fun _ _ _ => hm.triangle hc _ _ _)
  intro a b e
  exact (hm.dist_le_edge hc (D.adj q C e)).trans (D.ambient_le gc hl C a b)

/-- At each terminal the local potential agrees with distance in the
full reinstalled graph, even if the target is in another component. -/
theorem component_potential (hb : 1 ≤ B) (b : Z) (C : F.ConnectedComponent) :
    ∃ u : C.supp → ℝ, (∀ z : terminals Z C, u z = restored G l (label q) (name z) b) ∧
      ∀ x y, |u x - u y| ≤ B * intrinsic l C x y := by
  let := (D.lengths hl C).metric C.connected_toSimpleGraph
  let K : NNReal := ⟨B, zero_le_one.trans hb⟩
  let g (v : C.supp) := restored G l (label q) (label q v) b
  have he (z : terminals Z C) : g z = restored G l (label q) (name z) b := by
    unfold g
    rw [label_at, (H C).fixes]
  have hc := (D.labeled H.labeled).connected gc
  have hm := quotient_lengths gc hl (label q)
  have ha (x y : Z) :
      |restored G l (label q) x b - restored G l (label q) y b| ≤ restored G l (label q) x y := by
    apply abs_le.mpr
    unfold restored
    constructor
    · linarith only [hm.triangle hc y x b, hm.dist_symm hc y x]
    · linarith only [hm.triangle hc x y b]
  have hg : LipschitzOnWith K g (terminals Z C) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    let a : terminals Z C := ⟨x, hx⟩
    let d : terminals Z C := ⟨y, hy⟩
    change dist (g a) (g d) ≤ B * intrinsic l C a d
    rw [Real.dist_eq, he, he]
    exact (ha _ _).trans (D.component_bound gc hl H C a d)
  obtain ⟨u, hu, hu'⟩ := hg.extend_real
  refine ⟨u, fun z => (hu' z.property).symm.trans (he z), ?_⟩
  intro x y
  have h := hu.dist_le_mul x y
  rw [Real.dist_eq] at h
  exact h

#print axioms ambient_le
#print axioms component_bound
#print axioms component_potential

end Base
end GNRS.Vortex
