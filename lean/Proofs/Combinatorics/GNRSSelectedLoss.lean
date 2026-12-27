import Proofs.Combinatorics.GNRSProbeTables
import Proofs.Combinatorics.GNRSCutoffScales

/-!
# Signed loss for the actual selection rule

A common finite ensemble of padded partitions and a mesh satisfying
the explicit bounds in `Setup` give one choice of centers. For every
arclength walk system with the replacement and integration laws in
`Walks`, the signed cost using these profiles satisfies the uniform
estimate (14) of `Research/GNRSChangingLengths.md`.

In particular the selection event uses the very same probe as the
record bound. There is no further window, transfer, or count hypothesis.
The instantiation of the abstract walks by a geometric graph and the
padded partition theorem are separate inputs.
-/

noncomputable section
namespace GNRS.Changing.Setup

open RecordBlocks Windows

variable {X Λ Ω Ψ ι W : Type*} [MetricSpace X]
  (D : Setup X Λ Ω Ψ ι) (G : Walks X W)

/-- The constant multiplying each local record average. -/
def C₃ : ℝ := 1 / (D.a * D.q * (9 / 10))

lemma C₃_pos : 0 < D.C₃ := by
  have := D.tilt
  have := D.q_pos
  unfold C₃
  positivity

/-- The coefficient in (13) is independent of the threshold H, the
weights, the instance size, the chosen centers, and the walk. -/
def C₄ : ℝ := Table.coefficient D.K D.γ D.C₃ D.M D.J

variable [DecidableEq ι] [Fintype ι]
  {demands : ℕ → Set (X × ℝ)} {centers : ℕ → Set X} {S : Scales X} {U : Finset ℕ}

/-- Build the data for every local walk, even though the choices
of centers and the partition distributions precede the walks. -/
theorem tables (hp : ∀ p, ∃ Q, G.Parametrized p Q)
    (hs : D.Sized demands) (hsel : D.Selects centers demands)
    (hu : Consecutive D.levels U) (hlevels : S.radii = U.image scale)
    (hψ : ∀ j ∈ U, ∀ x, S.ψ (scale j) x = SelectedCenters.cutoff centers D.b j x) :
    G.HasTables S D.K D.γ D.C₃ D.M D.J D.H := by
  intro R _ p hlocal
  obtain ⟨B, sub, hr⟩ := Scales.prefix hlevels R
  have piece : Consecutive D.levels B := by
    refine ⟨fun _ hi => hu.subset (sub.subset hi), ?_⟩
    intro r i j hr hj hi lo up
    exact sub.between hr hj (hu.between (sub.subset hr) (sub.subset hj) hi lo up) lo up
  obtain ⟨Q, hQ⟩ := hp p
  have hl : 0 ≤ G.len p := dist_nonneg.trans (G.endpoint p)
  let T := D.table centers hQ.lip hl
  have rep : G.Represents S R p T B := by
    refine Walks.Represents.of_path Q rfl piece hr (fun j _ => hQ.ds _) ?_
    intro j hj t ht
    rw [hψ j (sub.subset hj)]
    exact D.table_weight centers hQ.lip hl j ht
  have hf := hQ.height D.lip
  have hg := hQ.radial D.o
  refine ⟨T, B, D.h ∘ Q, fun z => dist D.o (Q z), rep, rfl, rfl, rfl, hf, hg,
    D.marks centers hQ.lip hl (G.hasSegments hp) hs hsel, ?_⟩
  exact Table.localRecords_of_experiments (T := T) hQ.lip D.lip hf hg (hQ.geo hlocal)
    rep.through piece D.tilt D.tol D.q_pos (D.experiments centers hQ.lip hl piece)

/-- Equation (13) for the selected profiles on every walk satisfying
the local distance bound, uniformly over cutoffs. -/
theorem record_estimate (hp : ∀ p, ∃ Q, G.Parametrized p Q)
    (hs : D.Sized demands) (hsel : D.Selects centers demands)
    (hu : Consecutive D.levels U) (hlevels : S.radii = U.image scale)
    (hψ : ∀ j ∈ U, ∀ x, S.ψ (scale j) x = SelectedCenters.cutoff centers D.b j x) :
    G.RecordEstimate S D.C₄ D.H :=
  G.recordEstimate_of_tables S D.tol D.C₃_pos.le (D.tables G hp hs hsel hu hlevels hψ)

/-- Allow an arbitrary external factor obeying the logarithmic
Lipschitz bound in `Scales`. Any consecutive list can be used in the cost
even though every selection test sees the full list. -/
theorem loss (hp : ∀ p, ∃ Q, G.Parametrized p Q)
    (hs : D.Sized demands) (hsel : D.Selects centers demands)
    (hu : Consecutive D.levels U) (hlevels : S.radii = U.image scale)
    (hψ : ∀ j ∈ U, ∀ x, S.ψ (scale j) x = SelectedCenters.cutoff centers D.b j x)
    (absorb : 2 * D.C₄ ≤ D.H) (small : 2 * S.cap * D.C₄ ≤ S.τ)
    {p : W} (hmin : G.Minimizes S p) {R : ℝ} (hR : 0 ≤ R) (hmax : ∀ r ∈ S.radii, r ≤ R) :
    G.loss S S.radii p ≤ S.τ * (G.len p + R) :=
  G.total_loss S (by linarith only [D.H_ge] : 0 < D.H) absorb small
    (D.record_estimate G hp hs hsel hu hlevels hψ) hmin hR hmax

/-- Simultaneous form of (14) without the external factor, as used at
the first zero return. Select only once. The same centers work for every
consecutive piece, every shortening rate in the permitted interval and
every minimizing walk, including repeated closed walks. -/
theorem select_loss (hp : ∀ p, ∃ Q, G.Parametrized p Q)
    (hs : D.Sized demands) (absorb : 2 * D.C₄ ≤ D.H) :
    ∃ centers, D.Selects centers demands ∧
      ∀ U, Consecutive D.levels U →
      ∀ τ cap rate : ℝ, ∀ (hτ : 0 ≤ τ) (hτ' : τ ≤ 1 / 1000) (hc : 768 * cap ≤ τ * D.b)
        (hr : 0 ≤ rate) (hr' : rate ≤ cap), 2 * cap * D.C₄ ≤ τ →
        let S := cutoffScales U centers D.b τ cap rate D.b_pos hτ hτ' hc hr hr'
        ∀ p, G.Minimizes S p → ∀ R, 0 ≤ R → (∀ j ∈ U, scale j ≤ R) →
          G.loss S S.radii p ≤ τ * (G.len p + R) := by
  obtain ⟨C, hC⟩ := D.select hs
  refine ⟨C, hC, ?_⟩
  intro U hu τ cap rate hτ hτ' hc hr hr' hsmall S p hmin R hR hb
  refine D.loss G hp hs hC hu (S := S) rfl
    (cutoffScales_profile U C D.b τ cap rate D.b_pos hτ hτ' hc hr hr')
    absorb hsmall hmin hR ?_
  intro r hr
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (show r ∈ U.image scale from hr)
  exact hb j hj

#print axioms C₃_pos
#print axioms tables
#print axioms record_estimate
#print axioms loss
#print axioms select_loss

end GNRS.Changing.Setup
