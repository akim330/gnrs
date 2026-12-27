import Proofs.Combinatorics.GNRSWidthAvoidRates
import Proofs.Combinatorics.GNRSAssemblyCombine

/-!
# From route tests to separating edges

Use the retirement lemma `Schedule.Route.Tests.retirement` with
the display upper constant. As in `Assembly.Rates.separates`, every
separating adhesion is an internal station on a route leading to the
chosen descendant occurrence. A minimizing point in that adhesion
witnesses separation for the original vertices.
-/

noncomputable section
namespace GNRS.Width
open SimpleGraph Problem Assembly Avoid Metric

/-- The loss only uses the bound on old reservations. -/
def retirementLoss (k N : ℕ) (δ₀ δ : ℝ) :=
  (threshold k N δ₀ * gapLoss k N δ) ^ Schedule.capacity (max 1 k)

theorem retirementLoss_one (k : ℕ) {N : ℕ} {δ₀ : ℝ} (hn : 0 < N) (hd : 0 < δ₀)
    (δ : ℝ) : 1 ≤ retirementLoss k N δ₀ δ :=
  one_le_pow₀ (one_le_mul_of_one_le_of_one_le (threshold_one k hn hd) (gapLoss_one _ _ _))

namespace Display

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {n k N : ℕ} {l : V → V → ℝ}
  {T : Decomposition G n} {a δ₀ δ : ℝ} {h : V → ℝ} (P : Display T l h k a)
  {o : V} {E : Law P.X}

/-- Both tests apply to all chosen endpoint occurrences in one law. -/
def OnRoutes (W : Pieces T k) (ho : o ∈ T.bag 0) (E : Law P.X)
    (N : ℕ) (δ₀ δ : ℝ) : Prop :=
  let _ := P.hl.metric P.gc
  ∀ i j, ∀ x, ∀ hx : x ∈ T.bag i, ∀ y ∈ T.bag j,
    ∀ s, 0 < s → s ≤ (T.chain i).depth → ¬ T.Below j ((T.chain i).node s) →
      ((T.chain i).route W P.gc P.hl hx ho).Tests x y s (P.restrict E).cost
        (upper k) (initial N δ₀) (threshold k N δ₀) (gapLoss k N δ)

theorem edges {W : Pieces T k} {ho : o ∈ T.bag 0} (tests : P.OnRoutes W ho E N δ₀ δ) :
    T.Separates (distance G l) (P.restrict E) (retirementLoss k N δ₀ δ) := by
  let _ := P.hl.metric P.gc
  intro i j b hi hj x hx y hy
  have ne : b ≠ 0 := by
    rintro rfl
    exact hj (T.below_root _)
  obtain ⟨s,pos,sd,hs⟩ := (T.chain i).occurs hi ne
  have test := tests i j x hx y hy s pos sd (by rwa [hs])
  have step := test.retirement ((T.chain i).route_leaf W P.gc P.hl hx ho) (sd.trans (Nat.le_succ _))
  have station := (T.chain i).route_station W P.gc P.hl hx ho pos sd
  rw [hs] at station
  unfold Schedule.Route.d at step
  rw [station,(P.restrict E).symm y x] at step
  obtain ⟨z,hz,eq⟩ := (T.input b).toFinite.isCompact.exists_infDist_eq_dist (W.meets b ne) x
  exact ⟨z,hz,eq.ge.trans step⟩

omit [Fintype V] in
/-- Both the permanent root singleton and the incoming intersections
are admissible recording stations. -/
theorem launch_sub (ho : o ∈ T.bag 0) (b : Fin (n+1)) : T.launchSet o b ⊆ T.bag b := by
  by_cases eq : b = 0
  · rw [eq,Decomposition.launchSet,ite_eq_left rfl]
    exact Set.singleton_subset_iff.mpr ho
  rw [Decomposition.launchSet,ite_eq_right eq,Decomposition.input,ite_eq_right eq]
  exact Set.inter_subset_left

/-- A gap of at most the distance to a nonempty station is at most
the distance of an actual vertex pair. -/
theorem margin {C : Set V} (hc : C.Nonempty) (small : δ ≤ 1) (x : V) :
    ∃ v w, δ*P.toBag C x ≤ distance G l v w := by
  obtain ⟨y,hy⟩ := hc
  exact ⟨x,y,(mul_le_of_le_one_left (P.toBag_nonneg C x) small).trans (P.toBag_le x hy)⟩

end Display

#print axioms retirementLoss_one
#print axioms Display.OnRoutes
#print axioms Display.edges
#print axioms Display.launch_sub
#print axioms Display.margin

end GNRS.Width
