import Proofs.Combinatorics.GNRSRealFine
import Proofs.Combinatorics.GNRSRealMarginal
import Proofs.Combinatorics.GNRSSelectedPotential

/-!
# A common finite refinement and the edge sum of shortened distances

Equation (19) of §9 of `Research/GNRSChangingLengths.md`. Control all
the finitely many positive shortening densities on one subdivision.
If either endpoint is selected, charge the shortened edge at that
endpoint. Summing the pointwise bound (18) twice proves the estimate.
The distances in the sum are the actual shortest-path distances of
`GNRS.Problem` with the integrated shorter edge lengths.
-/

noncomputable section
namespace GNRS.Shifts
open Finset SimpleGraph Trace Windows.SelectedCenters

/-- Sum over the union of the two endpoint events. If both endpoints
are selected, it is harmless to pay at both. -/
lemma union_sum (L : Finset ℕ) (p q : ℕ → Prop) [DecidablePred p] [DecidablePred q]
    (m f g : ℕ → ℝ) {B ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (hg : ∀ j ∈ L, 0 ≤ g j)
    (ha : ∀ j ∈ L, m j ≤ 2 * f j * ℓ) (hb : ∀ j ∈ L, m j ≤ 2 * g j * ℓ)
    (hp : ∑ j ∈ L with p j, f j ≤ B) (hq : ∑ j ∈ L with q j, g j ≤ B) :
    ∑ j ∈ L with p j ∨ q j, m j ≤ 4 * B * ℓ := by
  calc
    _ ≤ ∑ j ∈ L, ((if p j then f j else 0) + (if q j then g j else 0)) * (2 * ℓ) := by
      rw [sum_filter]
      apply sum_le_sum
      intro j hj
      by_cases h : p j
      · have h' : 0 ≤ if q j then g j else 0 := by split <;> first | exact hg j hj | exact le_rfl
        rw [ite_eq_left (Or.inl h), ite_eq_left h]
        linarith only [ha j hj, mul_nonneg h' hℓ]
      · by_cases k : q j
        · rw [ite_eq_left (Or.inr k), ite_eq_right h, ite_eq_left k]
          linarith only [hb j hj]
        · simp [h,k]
    _ ≤ 4 * B * ℓ := by
      rw [← sum_mul, sum_add_distrib, ← sum_filter, ← sum_filter]
      linarith only [mul_le_mul_of_nonneg_right (add_le_add hp hq) hℓ]

/-- Integrate the bound by twice the starting density on the entire
closed edge. No assumption on the density outside that edge is needed. -/
lemma edge_integral {X V : Type*} [MetricSpace X] {G : SimpleGraph V} (N : Network X V G)
    (f : C(X, ℝ)) {x y : V} (e : G.Adj x y)
    (hf : ∀ t ∈ Set.Icc 0 (N.len x y), f (N.path x y t) ≤ 2 * f (N.pt x)) :
    N.length f x y ≤ 2 * f (N.pt x) * N.len x y := by
  calc
    _ ≤ ∫ _ in (0 : ℝ)..N.len x y, 2 * f (N.pt x) :=
      intervalIntegral.integral_mono_on (N.pos _ _ e).le
        ((f.continuous.comp (N.lip _ _ e).continuous).intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _) hf
    _ = _ := by
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      ring

variable {X : Type*} [MetricSpace X] (L : Finset ℕ) (centers : ℕ → Set X) (b : ℝ)

/-- Membership of `x` in the random set at level `j`, using a common
shift `θ` for all levels and all vertices. -/
abbrev active (θ : ℝ) (x : X) (j : ℕ) :=
  hit L (fun i => cutoff centers b i x) θ j

/-- Shortening by every listed level strictly below the current one.
This is exactly the density used by the selection and potential theorem. -/
def density (r : ℝ) (j : ℕ) : C(X, ℝ) :=
  Network.discount (Network.profile centers b (L.filter (· < j))) r

lemma density_pos (r : ℝ) (j : ℕ) (x : X) : 0 < density L centers b r j x :=
  Real.exp_pos _

lemma density_apply (r : ℝ) (j : ℕ) (x : X) :
    density L centers b r j x =
      Real.exp (-r * tail L (fun i => cutoff centers b i x) j) := by
  unfold density Network.discount Network.profile tail
  simp only [ContinuousMap.coe_mk, ContinuousMap.sum_apply]

/-- Equation (18), with the selected centers and clipped profiles. -/
theorem active_sum {r : ℝ} (hr : 0 < r) (θ : ℝ) (x : X) :
    ∑ j ∈ L with active L centers b θ x j, density L centers b r j x ≤ bound r := by
  simp only [density_apply]
  exact vertex_sum L _ θ (fun j _ => (cutoff_bounds centers b j x).1) hr

/-- Exact marginal probabilities at all vertices of the same finite
mesh. Only the shift is random in this experiment. -/
theorem active_law (S : Finset X) :
    ∃ (Ω : Finset ℝ) (m : ℝ → ℝ),
      (∀ θ ∈ Ω, θ ∈ Set.Ico 0 1 ∧ 0 ≤ m θ) ∧
      (∑ θ ∈ Ω, m θ) = 1 ∧
      ∀ (v : S) (j : ℕ), j ∈ L →
        (∑ θ ∈ Ω with active L centers b θ v.val j, m θ) = cutoff centers b j v.val :=
  shared_law L (fun (v : S) i => cutoff centers b i v.val)
    (fun v i _ => cutoff_bounds centers b i v.val)

variable {V : Type*} {G : SimpleGraph V} (N : Network X V G)

/-- The integrated lengths are positive and symmetric on the new edges. -/
lemma density_lengths (r : ℝ) (j : ℕ) :
    Problem.Lengths G (N.length (density L centers b r j)) :=
  ⟨N.shortened_pos (Network.profile centers b (L.filter (· < j))) r,
    N.length_symm (density L centers b r j)⟩

/-- If the density varies by a factor of at most two from the initial
value over each oriented edge, then (19) holds for every shift. -/
theorem edge_sum [Fintype V] (gc : G.Connected) {r : ℝ} (hr : 0 < r)
    (fine : ∀ x y, G.Adj x y → ∀ j ∈ L, ∀ t ∈ Set.Icc 0 (N.len x y),
      density L centers b r j (N.path x y t) ≤ 2 * density L centers b r j (N.pt x))
    (θ : ℝ) {x y : V} (e : G.Adj x y) :
    (∑ j ∈ L with active L centers b θ (N.pt x) j ∨ active L centers b θ (N.pt y) j,
      Problem.distance G (N.length (density L centers b r j)) x y) ≤
        4 * bound r * N.len x y := by
  apply union_sum L (active L centers b θ (N.pt x)) (active L centers b θ (N.pt y)) _
    (fun j => density L centers b r j (N.pt x)) (fun j => density L centers b r j (N.pt y))
    (N.pos _ _ e).le (fun j _ => (density_pos ..).le) _ _
    (active_sum L centers b hr θ _) (active_sum L centers b hr θ _)
  · intro j hj
    exact ((density_lengths L centers b N r j).dist_le_edge gc e).trans
      (edge_integral N _ e (fine x y e j hj))
  · intro j hj
    have hd := density_lengths L centers b N r j
    rw [hd.dist_symm gc x y, N.symm _ _ e]
    exact (hd.dist_le_edge gc e.symm).trans (edge_integral N _ e.symm (fine y x e.symm j hj))

#print axioms union_sum
#print axioms edge_integral
#print axioms density_pos
#print axioms density_apply
#print axioms active_sum
#print axioms active_law
#print axioms density_lengths
#print axioms edge_sum

end GNRS.Shifts

namespace GNRS.Trace.Tight
open SimpleGraph Shifts

variable {V : Type*} {G : SimpleGraph V} (T : Tight G) [Fintype V]

/-- Choose the mesh for (19) before choosing the shift. Any additional
finite refinement, for example the insertion of witness starts, works
for every shift and every edge simultaneously. -/
theorem refine_edge_sum (W : Finset T.Point) (L : Finset ℕ) (centers : ℕ → Set T.Point)
    (b : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ S : Finset T.Point, W ⊆ S ∧ (∀ v, T.network.pt v ∈ S) ∧
      ∀ M : Finset T.Point, S ⊆ M → ∀ θ : ℝ, ∀ x y : M, (T.subdivision M).Adj x y →
        (∑ j ∈ L with active L centers b θ x.val j ∨ active L centers b θ y.val j,
          Problem.distance (T.subdivision M)
            ((T.subnetwork M).length (density L centers b r j)) x y) ≤
          4 * bound r * dist x.val y.val := by
  obtain ⟨S, hW, hv, hf⟩ := T.refine_densities W
    (fun j : L => density L centers b r j.val) (fun j => density_pos L centers b r j.val)
  refine ⟨S, hW, hv, ?_⟩
  intro M hM θ x y e
  exact edge_sum L centers b (T.subnetwork M) (T.sub_connected M fun v => hM (hv v)) hr
    (fun a z f j hj => hf M hM a z f ⟨j,hj⟩) θ e

#print axioms refine_edge_sum

end GNRS.Trace.Tight
