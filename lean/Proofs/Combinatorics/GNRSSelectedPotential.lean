import Proofs.Combinatorics.GNRSEdgeWalks
import Proofs.Combinatorics.GNRSNetworkDensity
import Proofs.Combinatorics.GNRSSelectedLoss

/-!
# From the selected demands to an uphill potential

Equation (15) of §6 of `Research/GNRSChangingLengths.md`, for a tight
finite graph with a metric realization admitting shortest edge walks.
Use the mesh and partition laws from the planar argument. No loss
estimate, walk integration law, or comparison of the two notions of
minimality is assumed. The signed objective may use either orientation
of the tight height independently of the height in the tests.
-/

noncomputable section
namespace GNRS.Trace.Network

open SimpleGraph Changing RecordBlocks Windows.SelectedCenters Finset

variable {X Λ Ω Ψ ι V : Type*} [MetricSpace X] {G : SimpleGraph V}
  (N : Network X V G) (D : Setup X Λ Ω Ψ ι)

/-- The exact sum in the exponent of the shortening density. -/
def profile (centers : ℕ → Set X) (b : ℝ) (U : Finset ℕ) : C(X, ℝ) :=
  ∑ j ∈ U, (⟨cutoff centers b j, continuous_cutoff centers b j⟩ : C(X, ℝ))

lemma profile_nonneg (centers : ℕ → Set X) (b : ℝ) (U : Finset ℕ) (x : X) :
    0 ≤ profile centers b U x := by
  rw [profile, ContinuousMap.sum_apply]
  exact sum_nonneg (fun j _ => (cutoff_bounds centers b j x).1)

/-- Recover exactly the same density from the real radii used by the
walk induction. This includes empty ranges. -/
theorem density_eq {S : Scales X} {centers : ℕ → Set X} {U : Finset ℕ}
    (b : ℝ) (hr : S.radii = U.image scale)
    (hψ : ∀ j ∈ U, ∀ x, S.ψ (scale j) x = cutoff centers b j x) :
    S.density S.radii = discount (profile centers b U) S.rate := by
  have hm : S.mass S.radii = profile centers b U := by
    have mono : StrictMono scale := pow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)
    rw [Scales.mass, hr, sum_image mono.injective.injOn, profile]
    exact sum_congr rfl fun j hj => ContinuousMap.ext (hψ j hj)
  ext x
  simp only [Scales.density, discount, hm, ContinuousMap.coe_mk]

variable [Fintype V] [DecidableEq ι] [Fintype ι]
  {demands : ℕ → Set (X × ℝ)} {centers : ℕ → Set X} {U : Finset ℕ}
  {τ cap : ℝ}

/-- Equation (14) gives loss control uniformly over the whole
interpolation of the edge lengths. First choose one upper bound on
the occupied radii, independent of the minimizing closed walk. -/
theorem loss_control (gc : G.Connected) (hg : Geodesic N.Piece)
    (hs : D.Sized demands) (hsel : D.Selects centers demands)
    (hu : Consecutive D.levels U) (absorb : 2 * D.C₄ ≤ D.H)
    (hτ : 0 ≤ τ) (hτ' : τ ≤ 1 / 1000) (hc : 768 * cap ≤ τ * D.b)
    (small : 2 * cap * D.C₄ ≤ τ) :
    Signed.LossControl G N.len N.height (N.shortened (profile centers D.b U)) cap := by
  let R := ∑ j ∈ U, scale j
  have hR : 0 ≤ R := sum_nonneg fun j _ => (scale_pos j).le
  intro t ht
  let S := cutoffScales U centers D.b τ cap t D.b_pos hτ hτ' hc ht.1 ht.2
  have hm : ∀ r ∈ S.radii, r ≤ R := by
    intro r hr
    obtain ⟨j, hj, rfl⟩ := mem_image.mp (show r ∈ U.image scale from hr)
    exact single_le_sum (f := scale) (fun i _ => (scale_pos i).le) hj
  have hψ : ∀ j ∈ U, ∀ x, S.ψ (scale j) x = cutoff centers D.b j x :=
    cutoffScales_profile U centers D.b τ cap t D.b_pos hτ hτ' hc ht.1 ht.2
  have hw : S.weight = S.density S.radii := by
    ext x
    change Real.exp 0 * S.density S.radii x = S.density S.radii x
    rw [Real.exp_zero, one_mul]
  have eq : N.shortened (profile centers D.b U) t = N.length S.weight := by
    rw [hw, density_eq D.b (S := S) rfl hψ]
    rfl
  refine ⟨τ * R, ?_⟩
  intro v p hp
  rw [eq] at hp ⊢
  obtain ⟨q, hq, hl, hd⟩ := N.minimizing gc hg S hp
  have bound := D.loss (N.system hg) (N.parametrized hg) hs hsel hu (S := S)
    rfl hψ absorb small hq hR hm
  have le : 0 ≤ (N.system hg).len q := dist_nonneg.trans ((N.system hg).endpoint q)
  rw [Walks.loss, map_sub, Walks.ds_one, ← hw, hd] at bound
  change _ ≤ τ * ((N.system hg).len q + R) at bound
  rw [← hl]
  linarith only [bound, le, mul_le_mul_of_nonneg_right hτ' le]

/-- A potential for the actual new lengths at any one range of levels.
The construction of its vertex values uses shortest signed costs to a
fixed vertex once all nontrivial returns are known to be positive. -/
theorem potential (gc : G.Connected) (hg : Geodesic N.Piece)
    (hs : D.Sized demands) (hsel : D.Selects centers demands)
    (hu : Consecutive D.levels U) (absorb : 2 * D.C₄ ≤ D.H)
    (hτ : 0 ≤ τ) (hτ' : τ ≤ 1 / 1000) (hc : 768 * cap ≤ τ * D.b)
    (small : 2 * cap * D.C₄ ≤ τ) (hc₀ : 0 ≤ cap) :
    ∃ P : V → ℝ, ∀ v w, G.Adj v w → N.height v < N.height w →
      P v < P w ∧ N.shortened (profile centers D.b U) cap v w / 1000 ≤ P w - P v ∧
        P w - P v ≤ 2001 * N.shortened (profile centers D.b U) cap v w / 1000 := by
  let g := profile centers D.b U
  have hn : ∀ x, 0 ≤ g x := profile_nonneg centers D.b U
  exact Signed.signedPotential gc (m := N.shortened g) (h := N.height) hc₀ N.pos
    N.tight (N.shortened_zero g) (N.shortened_cont g)
    (fun t ht => N.shortened_le g hn t ht.1) (N.length_symm (discount g cap))
    (N.shortened_pos g cap) (N.loss_control D gc hg hs hsel hu absorb hτ hτ' hc small)

universe v

/-- Simultaneous selection and potential theorem. The centers are
independent of the graph charts, cutoff, sign of the tight orientation,
and shortening rate. The mesh and laws are those of the fixed setup D. -/
theorem select_potential (hs : D.Sized demands) (absorb : 2 * D.C₄ ≤ D.H) :
    ∃ centers, D.Selects centers demands ∧
      ∀ U, Consecutive D.levels U →
      ∀ τ cap : ℝ, 0 ≤ τ → τ ≤ 1 / 1000 → 768 * cap ≤ τ * D.b →
      2 * cap * D.C₄ ≤ τ → 0 ≤ cap →
      ∀ (V : Type v) [Fintype V] (G : SimpleGraph V) (N : Network X V G), G.Connected → Geodesic N.Piece →
      ∃ P : V → ℝ, ∀ v w, G.Adj v w → N.height v < N.height w →
        P v < P w ∧ N.shortened (profile centers D.b U) cap v w / 1000 ≤ P w - P v ∧
          P w - P v ≤ 2001 * N.shortened (profile centers D.b U) cap v w / 1000 := by
  obtain ⟨C, hC⟩ := D.select hs
  exact ⟨C, hC, fun _ hu _ _ hτ hτ' hc small hc₀ _ _ _ N gc hg =>
    N.potential D gc hg hs hC hu absorb hτ hτ' hc small hc₀⟩

#print axioms profile_nonneg
#print axioms density_eq
#print axioms loss_control
#print axioms potential
#print axioms select_potential

end GNRS.Trace.Network
