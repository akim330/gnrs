import Proofs.Combinatorics.GNRSColumnProcess
import Proofs.Combinatorics.GNRSColumnSeparationScales
import Proofs.Combinatorics.GNRSColumnSeparationDamage

/-!
# Certificates in an actual dyadic schedule

Number steps from the fine end. Frame k+1 is the input to step k
and frame k is its output. A certificate at step j therefore lives
through j more updates. The final frame is always frame zero.

Both the movement bound and the bound after refinement use the very
same updates that produce the finite law. In particular, a successful
tip test may use a purely geometric separator fixed before exposing
any of the later updates.
-/

noncomputable section
namespace GNRS.Column
open MeasureTheory SimpleGraph Problem Separation
open scoped symmDiff

/-- Symmetric-difference movement in a recorded update is precisely
the absolute change of the transient threshold field. -/
theorem Update.movement {X I Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {d : X → X → ℝ} {H : X → ℝ} {s : ℝ} {F G : Frame X I μ} {P : X → ℝ}
    (u : Update d H s F G P) (v : X) :
    μ ({ω | F.active H ω v} ∆ {ω | G.active H ω v}) =
      ENNReal.ofReal |P v - F.field v| := by
  have step : {ω | G.active H ω v} = (F.chart v).region (H v) (P v) :=
    Set.ext fun ω => u.test_old ω v
  rw [step]
  change μ ((F.chart v).region (H v) (F.field v) ∆ _) = _
  rw [Chart.distance, sub_self, abs_zero, max_eq_right (abs_nonneg _), abs_sub_comm]

namespace Root.Links
variable {V : Type*} {J : SimpleGraph V} {l : V → V → ℝ} {o : V}
  {R : Root J l o} {D : R.Links} {m N : ℕ} {base : ℤ} {i : Fin m}

/-- A separator ending at q. Every switch that exits the chosen side
arrives below q on its column or on another copy of q. -/
def Barrier (D : R.Links) (x y : V) (q : R.Index × ℝ) : Prop :=
  ∃ side : R.Index → Prop, side (.inl x) ∧ ¬ side (.inl y) ∧
    ∀ u v t, D.Switch u v t → side u → ¬ side v →
      t ≤ q.2 ∧ (v = q.1 ∨ D.Switch v q.1 q.2)

/-- Any later active path across this separator forces the tip active. -/
theorem Barrier.forces {x y : V} {q : R.Index × ℝ} (bar : D.Barrier x y q)
    {Ω : Type*} [MeasurableSpace Ω] (A : Activity D Ω) (ω : Ω)
    (path : Relation.ReflTransGen (A.link ω) (.inl x) (.inl y)) :
    ω ∈ A.region q.1 q.2 := by
  obtain ⟨side, hx, hy, exit⟩ := bar
  have word : Packing.Word (A.link ω) (fun _ => True) (.inl x) (.inl y) :=
    ⟨trivial, Relation.ReflTransGen.mono (fun _ _ h => ⟨trivial, h, trivial⟩) _ _ path⟩
  obtain ⟨u, v, _, _, ⟨t, sw, h⟩, hu, hv⟩ := word.exit side hx hy
  obtain ⟨le, endpt⟩ := exit u v t sw hu hv
  have active := A.nested v le (show ω ∈ A.region v t from (A.agree sw) ▸ h)
  rcases endpt with e | e
  · rwa [← e]
  · rwa [← A.agree e]

/-- One deterministic outcome for one system in a schedule. -/
structure Schedule (D : R.Links) (base : ℤ) (i : Fin m) (N : ℕ) where
  /-- Label functions live on a single space throughout the run. -/
  Label : Type
  measurable : MeasurableSpace Label
  μ : Measure Label
  /-- Type of available chart identifiers. -/
  Id : Type
  /-- Only indices 0 to N+1 are inspected. -/
  state : ℕ → Frame (R.Index × ℝ) Id μ
  /-- Every column starts in the same chart. -/
  one : ∀ p q, (state (N+1)).name p = (state (N+1)).name q
  /-- The unmodified threshold is the height. -/
  zero : ∀ p, (state (N+1)).field p = 0
  /-- Transient field and local rules for each of the prescribed scales. -/
  step : ∀ k ≤ N, ∃ P, Update D.metric Prod.snd (radius base i k) (state (k+1)) (state k) P

attribute [instance] Schedule.measurable

namespace Schedule
variable (T : Schedule D base i N)

/-- The step order agrees with the spacing convention in Appendix A. -/
lemma run (gap : 200000000000 < (2 : ℝ)^m) (k : ℕ) (hk : k ≤ N)
    (S : ℝ) (hs : radius base i k ≤ S) :
    Run D.metric Prod.snd S (T.state (k+1)) (T.state 0) := by
  induction k generalizing S with
  | zero =>
    obtain ⟨P, u⟩ := T.step 0 hk
    exact .step hs u .done
  | succ k ih =>
    obtain ⟨P, u⟩ := T.step (k+1) hk
    refine .step hs u (ih (by omega) _ ?_)
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 200000000000), radius_add, pow_one]
    exact mul_le_mul_of_nonneg_left gap.le (radius_pos ..).le

/-- Forget the scale names, retaining the execution and all its labels. -/
def process (gap : 200000000000 < (2 : ℝ)^m) : Process D :=
  ⟨T.Label, T.measurable, T.μ, T.Id, T.state (N+1), T.state 0, T.one, T.zero,
    radius base i N, T.run gap N le_rfl _ le_rfl⟩

/-- Follow one point from the test frame j to the final frame. -/
def event (j : ℕ) (v : R.Index × ℝ) (k : ℕ) : Set T.Label :=
  {ω | (T.state (j-k)).active Prod.snd ω v}

/-- One unit of movement per scale suffices since the fields already
include the small threshold multiplier. -/
lemma movement {j : ℕ} (hj : j ≤ N) (v : R.Index × ℝ) :
    Movement T.μ j (fun k => 1 * radius base i (j - (k+1))) (T.event j v) := by
  intro k hk
  obtain ⟨P, u⟩ := T.step (j-(k+1)) (by omega)
  have eq : j-k = j-(k+1)+1 := by omega
  unfold event
  rw [eq, measureReal_def, u.movement, ENNReal.toReal_ofReal (abs_nonneg _)]
  exact ⟨ENNReal.ofReal_ne_top, by linarith only [u.move v, u.pos]⟩

/-- Original vertex as a marked point of the column model. -/
def point (R : Root J l o) (x : V) : R.Index × ℝ := (.inl x, distance J l o x)

/-- Local success in this system. A component test requires the
refined system and a fixed geometric separator. All other witnesses
only involve the label sets immediately after step j. -/
def Hit (split : Bool) (b : ℝ) (x y : V) (j : ℕ) : Prop :=
  ∃ (refined : Bool) (q : R.Index × ℝ) (S : Set T.Label),
    (refined = true → split = true ∧ D.Barrier x y q) ∧ T.μ S ≠ ⊤ ∧
    S ⊆ test refined (T.event j (point R x) 0) (T.event j (point R y) 0) (T.event j q 0) ∧
    b * radius base i j ≤ T.μ.real S

variable [Fintype V] (gap : 200000000000 < (2 : ℝ)^m)

include gap in
/-- The full directed estimate ensures finiteness even when the label
space includes arbitrarily low common thresholds. -/
lemma finite_loss (split : Bool) (x y : V) :
    T.μ (((T.process gap).output split).loss x {y}) ≠ ⊤ := by
  let A := (T.process gap).output split
  let r := distance J l x y + distance J l o x - distance J l o y
  have hr : 0 ≤ r := by dsimp [r]; linarith only [R.lengths.triangle R.connected o x y]
  have h := A.loss_bound R.connected R.lengths o ((T.process gap).recorded split).linked
    ((T.process gap).compared split) x r hr
  refine measure_ne_top_of_subset ?_ (ne_of_lt (h.trans_lt ENNReal.ofReal_lt_top))
  rintro ω ⟨hx, z, hz, miss⟩
  exact ⟨hx, z, by rw [Set.mem_ofPred_eq, Set.mem_singleton_iff.mp hz], miss⟩

include gap in
/-- Convert an immediate successful test to a certificate for the
final two-system average. Later choices may depend on earlier ones. -/
theorem survives {split : Bool} {b : ℝ} {x y : V} {j : ℕ} (hj : j ≤ N)
    (hit : T.Hit split b x y j) :
    ∃ cert : ℕ → ℝ, b * radius base i j ≤ cert 0 ∧
      (∀ k < j, cert k - cert (k+1) ≤ 3 * 1 * radius base i (j-(k+1))) ∧
      cert j ≤ ((T.process gap).output split).law.cost x y := by
  obtain ⟨ref, q, S, bar, hf, good, gain⟩ := hit
  have endpt (z : V) : T.event j (point R z) j =
      {ω | ((T.process gap).output split).active ω z} := by
    rw [event, Nat.sub_self]
    exact ((T.process gap).vertex_set split z).symm
  refine certificate _ x y ref j _ _ _ (endpt x) (endpt y) ?_
    (T.finite_loss gap split x y) (T.finite_loss gap split y x) S hf good gain _
    (T.movement hj _) (T.movement hj _) (T.movement hj q)
  intro h ω rel
  obtain ⟨hs, cut⟩ := bar h
  rw [event, Nat.sub_self]
  exact cut.forces (T.process gap).activity ω (rel.2.2 hs)

#print axioms Update.movement
#print axioms Barrier.forces
#print axioms run
#print axioms movement
#print axioms finite_loss
#print axioms survives

end Schedule
end Root.Links
end GNRS.Column
