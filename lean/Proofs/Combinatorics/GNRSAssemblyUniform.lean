import Proofs.Combinatorics.GNRSAssemblyCombine
import Proofs.Combinatorics.GNRSAssemblyDirect
import Proofs.Combinatorics.GNRSAssemblyScheduleRoute

/-!
# The uniform implication for §§7–8

This file connects the actual tree paths, the retirement schedule, the
common-bag estimate and the final normalization. The construction of the
local core and separator laws is a separate proposition `Construction`,
proved in `GNRSAssemblyTheorem`.
The active-run and both temporary laws are obtained from the inputs.
-/

noncomputable section
namespace GNRS.Assembly
open SimpleGraph Problem Metric

universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {n k : ℕ} {T : Decomposition G n}
  {l : V → V → ℝ} {h : V → ℝ} {E : Law V}

/-- Constants for the two retirement tests, chosen before the graph
and the decomposition. -/
structure Rates where
  /-- Lower factor through retirement. -/
  b₀ : ℝ
  /-- Loss in the test at a positive distance from a station. -/
  gap : ℝ
  launch_pos : 0 < b₀
  gap_ge : 1 ≤ gap

namespace Rates
variable (r : Rates)

/-- Schedule parameter at upper constant one. -/
def K : ℝ := 1 + 2/r.b₀

/-- Only the number of old reservations affects the exponent. -/
def loss (k : ℕ) : ℝ := (r.K * r.gap) ^ Schedule.capacity (max 1 k)

/-- At an active scale use a padding radius sufficiently small for
the return from representatives in the parent of the launch. -/
def ε (γ : ℝ) : ℝ := min (1/8) (γ/8)

lemma tiny_pos {γ : ℝ} (hg : 0 < γ) : 0 < ε γ :=
  lt_min (by norm_num) (div_pos hg (by norm_num))

/-- Final lower factor, including the average of the three measures. -/
def lower (k : ℕ) (α π γ : ℝ) : ℝ :=
  factor (min (γ/4) (Slots.runFactor k α π (ε γ))) (r.loss k)

theorem loss_ge (k : ℕ) : 1 ≤ r.loss k := by
  have hk : 1 ≤ r.K := le_add_of_nonneg_right (div_nonneg (by norm_num) r.launch_pos.le)
  exact one_le_pow₀ (one_le_mul_of_one_le_of_one_le hk r.gap_ge)

theorem lower_range (k : ℕ) {α π γ : ℝ} (ha : 0 < α) (hp : 0 < π) (hg : 0 < γ) :
    0 < r.lower k α π γ ∧ r.lower k α π γ ≤ 1 :=
  factor_range (lt_min (div_pos hg (by norm_num))
    (Slots.runFactor_pos k ha hp (tiny_pos hg))) (r.loss_ge k)

/-- For every internal station compare a descendant leaf with any
original occurrence on the parent side. Both tests refer to the
same already averaged global disagreement distance. -/
def OnRoutes (P : Pieces T k) (gc : G.Connected) (hl : Lengths G l)
    (E : Law V) {o : V} (ho : o ∈ T.bag 0) : Prop :=
  let _ := hl.metric gc
  ∀ i j, ∀ x, ∀ hx : x ∈ T.bag i, ∀ y ∈ T.bag j,
    ∀ s, 0 < s → s ≤ (T.chain i).depth → ¬ T.Below j ((T.chain i).node s) →
      ((T.chain i).route P gc hl hx ho).Tests x y s E.cost 1 r.b₀ r.K r.gap

/-- Every separating adhesion is an internal station on the route to
the chosen occurrence. Attainment of the distance gives the actual
representative in that adhesion. -/
theorem separates (P : Pieces T k) (gc : G.Connected) (hl : Lengths G l)
    {o : V} {ho : o ∈ T.bag 0} (tests : r.OnRoutes P gc hl E ho) :
    T.Separates (distance G l) E (r.loss k) := by
  let _ := hl.metric gc
  intro i j a hi hj x hx y hy
  have ha : a ≠ 0 := by
    intro eq
    subst a
    exact hj (T.below_root _)
  obtain ⟨s,pos,sd,hs⟩ := (T.chain i).occurs hi ha
  have test := tests i j x hx y hy s pos sd (by rwa [hs])
  have step := test.retirement ((T.chain i).route_leaf P gc hl hx ho) (sd.trans (Nat.le_succ _))
  have station := (T.chain i).route_station P gc hl hx ho pos sd
  rw [hs] at station
  unfold Schedule.Route.d at step
  rw [station,E.symm y x] at step
  obtain ⟨z,hz,eq⟩ := (T.input a).toFinite.isCompact.exists_infDist_eq_dist (P.meets a ha) x
  exact ⟨z,hz,eq.ge.trans step⟩

#print axioms tiny_pos
#print axioms loss_ge
#print axioms lower_range
#print axioms separates
end Rates

/-- Joint specification of the local core and separator laws for
nontrivial graphs. The retirement tests are stated directly on the
schedule, without assuming the resulting separator inequality. -/
def Construction : Prop :=
  ∀ (k b : ℕ) (β α π : ℝ), 0 < β → 0 < α → α ≤ 1/8 → 0 < π →
    ∃ (r : Rates) (γ₀ : ℝ), 0 < γ₀ ∧
      ∀ (V : Type u) [Fintype V] [Nontrivial V] (G : SimpleGraph V) (gc : G.Connected)
        (n : ℕ) (T : Decomposition G n) (P : Pieces T k), P.Cores b β →
      ∀ l (hl : Lengths G l), Padding (distance G l) α π →
      ∀ h : V → ℝ, (∀ x y, |h x - h y| ≤ distance G l x y) →
        ∃ (C E : Law V) (o : V) (ho : o ∈ T.bag 0),
          Fits (distance G l) h C ∧ Fits (distance G l) h E ∧
          T.LocalCore gc hl (k+b+1) α γ₀ C ∧
          r.OnRoutes P gc hl E ho

/-- The uniform conclusion from the local estimates. A singleton has
no positive scales and uses the zero law at the very same factor. -/
theorem assembly_of_construction (build : Construction.{u}) : AssemblyTheorem.{u} := by
  intro k b β α π hβ hα ha hπ
  obtain ⟨r,γ₀,h₀,works⟩ := build k b β α π hβ hα ha hπ
  let γ := directFactor k (k+b+1) α π γ₀
  have hg : 0 < γ := directFactor_pos k (k+b+1) hα hπ h₀
  refine ⟨r.lower k α π γ, (r.lower_range k hα hπ hg).1, (r.lower_range k hα hπ hg).2, ?_⟩
  intro V _ G gc n T P cores l hl pad h hh
  rcases subsingleton_or_nontrivial V with tiny | many
  · refine ⟨Law.blank 0 le_rfl, ?_, ?_⟩
    · intro x y
      rw [tiny.elim x y,sub_self,sub_self]
    · intro x y
      simp only [tiny.elim x y, hl.dist_zero gc, mul_zero, Law.blank_cost, le_refl, and_self]
  · obtain ⟨C,E,o,ho,hc,he,core,tests⟩ :=
      works V G gc n T P cores l hl pad h hh
    obtain ⟨R,hr,direct⟩ := T.direct_of_local P gc hl hh pad hα ha hc core
    have tiny : Rates.ε γ ≤ 1/8 := min_le_left ..
    obtain ⟨A,hA,frozen⟩ := Slots.frozen T P gc hl hh pad hα (by linarith only [ha]) hπ
      (Rates.tiny_pos hg) (by linarith only [tiny])
    exact combine gc hl hg (Slots.runFactor_pos k hα hπ (Rates.tiny_pos hg)) tiny
      (min_le_right ..) (r.loss_ge k)
      hr hA he direct frozen (r.separates P gc hl tests)

#print axioms Construction
#print axioms assembly_of_construction
end GNRS.Assembly
