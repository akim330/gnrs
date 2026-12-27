import Proofs.Combinatorics.GNRSNetwork

/-!
# Extending a signed vertex potential along every edge

In §6 of Research/GNRSChangingLengths.md a minimizing closed vertex walk
must compete with walks that may turn inside edges. A vertex potential
bounds every such competitor once the potential inequalities hold on all
subintervals. On an uphill edge take the larger of the two lower bounds
propagated from its endpoints, using weighted arclength as coordinate.
The endpoint inequalities ensure agreement at the vertices.
-/

noncomputable section
namespace GNRS.Trace.Network

open SimpleGraph

variable {X V : Type*} [MetricSpace X] {G : SimpleGraph V} (N : Network X V G)

/-- Traversing a subarc backwards preserves its unsigned weighted length.
The two path parametrizations agree after reflection only on the edge. -/
theorem integral_reverse (f : C(X, ℝ)) (v w : V) (e : G.Adj v w)
    (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ N.len v w) :
    (∫ r in s..t, f (N.path v w r)) =
      ∫ r in N.len v w - t..N.len v w - s, f (N.path w v r) := by
  rw [← intervalIntegral.integral_comp_sub_left (fun r => f (N.path w v r)) (N.len v w)]
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le hst]
  intro r hr
  exact congrArg f (N.reverse v w e r ⟨hs.trans hr.1, hr.2.trans ht⟩)

/-- The weighted length of a whole edge is independent of orientation. -/
theorem length_symm (f : C(X, ℝ)) (v w : V) (e : G.Adj v w) :
    N.length f v w = N.length f w v := by
  unfold length
  rw [N.integral_reverse f v w e 0 (N.len v w) le_rfl (N.pos v w e).le le_rfl,
    sub_self, sub_zero, N.symm v w e]

/-- Glue prescribed values at the vertices and on the open uphill edges.
No value is prescribed away from the realization. -/
lemma glue (P : V → ℝ) (A : V → V → ℝ → ℝ) (x : X) :
    ∃ z : ℝ,
      (∀ v, N.pt v = x → z = P v) ∧
      ∀ v w, G.Adj v w → N.height v < N.height w →
        ∀ s ∈ Set.Ioo 0 (N.len v w), N.path v w s = x → z = A v w s := by
  by_cases hx : ∃ v, N.pt v = x
  · obtain ⟨v, rfl⟩ := hx
    refine ⟨P v, fun u hu => congrArg P (N.injective hu).symm, ?_⟩
    exact fun a b e _ s hs he => (N.interior a b e s hs v he).elim
  -- Each nonvertex lies in at most one uphill edge, at a unique time.
  by_cases hi : ∃ v w, G.Adj v w ∧ N.height v < N.height w ∧
      ∃ t ∈ Set.Ioo 0 (N.len v w), N.path v w t = x
  · obtain ⟨v, w, e, up, t, ht, he⟩ := hi
    refine ⟨A v w t, fun u hu => (hx ⟨u, hu⟩).elim, ?_⟩
    intro a b e' up' s hs he'
    obtain ⟨rfl, rfl, rfl⟩ :=
      N.disjoint v w a b e e' up up' t ht s hs (he.trans he'.symm)
    rfl
  exact ⟨0, fun u hu => (hx ⟨u, hu⟩).elim,
    fun v w e up t ht he => (hi ⟨v, w, e, up, t, ht, he⟩).elim⟩

/-- At weighted distance `x` from an uphill edge's start, both endpoint
values `a` and `b` impose lower bounds. Here `m` is the total weight. -/
private def lower (a b m x : ℝ) : ℝ :=
  max (a + x / 1000) (b - 2001 * (m - x) / 1000)

/-- Each affine function has slope between the allowed bounds. Taking
the maximum preserves both increment inequalities, even at the switch. -/
private lemma lower_inc (a b m x d : ℝ) (hd : 0 ≤ d) :
    lower a b m x + d / 1000 ≤ lower a b m (x + d) ∧
    lower a b m (x + d) ≤ lower a b m x + 2001 * d / 1000 := by
  unfold lower
  constructor <;> rw [← max_add_add_right] <;> apply max_le_max <;> linarith

/-- The proposed formula along an uphill edge, including its endpoints. -/
private def formula (f : C(X, ℝ)) (P : V → ℝ) (v w : V) (s : ℝ) : ℝ :=
  lower (P v) (P w) (N.length f v w) (∫ r in (0 : ℝ)..s, f (N.path v w r))

/-- Additivity of weighted arclength converts the scalar estimate into
the two signed potential inequalities on an uphill edge. -/
private lemma formula_inc (f : C(X, ℝ)) (hf : ∀ x, 0 < f x) (P : V → ℝ)
    (v w : V) (e : G.Adj v w) (s t : ℝ) (hst : s ≤ t) :
    N.formula f P v w s + (∫ r in s..t, f (N.path v w r)) / 1000 ≤ N.formula f P v w t ∧
    N.formula f P v w t ≤ N.formula f P v w s +
      2001 * (∫ r in s..t, f (N.path v w r)) / 1000 := by
  have hc : Continuous (fun r => f (N.path v w r)) := f.continuous.comp (N.lip v w e).continuous
  have hd : 0 ≤ ∫ r in s..t, f (N.path v w r) :=
    intervalIntegral.integral_nonneg hst fun _ _ => (hf _).le
  unfold formula
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 s)
    (hc.intervalIntegrable s t)]
  exact lower_inc _ _ _ _ _ hd

/-- The vertex inequalities in the two orientations ensure that the
interpolation takes precisely the specified endpoint values. -/
private lemma formula_endpoints (f : C(X, ℝ)) (P : V → ℝ)
    (hp : ∀ v w, G.Adj v w → P v ≤ Signed.signed N.height (N.length f) v w + P w)
    (v w : V) (e : G.Adj v w) (up : N.height v < N.height w) :
    N.formula f P v w 0 = P v ∧ N.formula f P v w (N.len v w) = P w := by
  constructor
  · have h := hp w v e.symm
    rw [Signed.signed, ite_eq_right (not_lt.mpr up.le), ← N.length_symm f v w e] at h
    rw [formula, intervalIntegral.integral_same, lower, zero_div, add_zero, sub_zero]
    exact max_eq_left (by linarith only [h])
  · have h := hp v w e
    rw [Signed.signed, ite_eq_left up] at h
    change lower (P v) (P w) (N.length f v w) (N.length f v w) = P w
    rw [lower, sub_self, mul_zero, zero_div, sub_zero]
    exact max_eq_right (by linarith only [h])

/-- Extend a feasible vertex potential to a potential valid on every
closed subinterval in either orientation. The extension also agrees with
the vertex values at isolated vertices. -/
theorem extend_with_vertices (f : C(X, ℝ)) (hf : ∀ x, 0 < f x) (P : V → ℝ)
    (hp : ∀ v w, G.Adj v w → P v ≤ Signed.signed N.height (N.length f) v w + P w) :
    ∃ F : X → ℝ, (∀ v, F (N.pt v) = P v) ∧
      ∀ v w, G.Adj v w → ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ N.len v w →
        F (N.path v w s) ≤ N.rate v w * (∫ r in s..t, f (N.path v w r)) + F (N.path v w t) := by
  obtain ⟨F, hF⟩ := Classical.axiomOfChoice (N.glue P (N.formula f P))
  have vertex : ∀ v, F (N.pt v) = P v := fun v => (hF _).1 v rfl
  -- The formula for the open edge continues to hold at both endpoints.
  have along : ∀ v w, G.Adj v w → N.height v < N.height w →
      ∀ s, 0 ≤ s → s ≤ N.len v w → F (N.path v w s) = N.formula f P v w s := by
    intro v w e up s hs hs'
    obtain ⟨h0, h1⟩ := N.formula_endpoints f P hp v w e up
    rcases hs.eq_or_lt with rfl | hs
    · rw [N.start v w e, vertex, h0]
    rcases hs'.eq_or_lt with rfl | hs'
    · rw [N.finish v w e, vertex, h1]
    exact (hF _).2 v w e up s ⟨hs, hs'⟩ rfl
  refine ⟨F, vertex, ?_⟩
  intro v w e s t hs hst ht
  -- Tightness and positive length rule out horizontal edges.
  have hlen := N.pos v w e
  rw [N.tight v w e] at hlen
  have hne : N.height w ≠ N.height v := sub_ne_zero.mp (abs_pos.mp hlen)
  rcases lt_or_gt_of_ne hne.symm with up | down
  · rw [rate, ite_eq_left up, along v w e up s hs (hst.trans ht),
      along v w e up t (hs.trans hst) ht]
    linarith only [(N.formula_inc f hf P v w e s t hst).1]
  · -- Reflect both endpoints and the integral into the uphill orientation.
    have hs' : N.len v w - s ≤ N.len w v := (sub_le_self _ hs).trans_eq (N.symm v w e)
    have ht' := sub_nonneg.mpr ht
    have hst' := sub_le_sub_left hst (N.len v w)
    rw [rate, ite_eq_right (not_lt.mpr down.le), N.reverse v w e s ⟨hs, hst.trans ht⟩,
      N.reverse v w e t ⟨hs.trans hst, ht⟩, N.integral_reverse f v w e s t hs hst ht,
      along w v e.symm down _ (ht'.trans hst') hs',
      along w v e.symm down _ ht' (hst'.trans hs')]
    linarith only [(N.formula_inc f hf P w v e.symm _ _ hst').2]

/-- The subarc inequalities alone suffice for a closed competitor, since
the potential differences telescope even at turns inside edges. -/
theorem extend (f : C(X, ℝ)) (hf : ∀ x, 0 < f x) (P : V → ℝ)
    (hp : ∀ v w, G.Adj v w → P v ≤ Signed.signed N.height (N.length f) v w + P w) :
    ∃ F : X → ℝ, ∀ v w, G.Adj v w → ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ N.len v w →
      F (N.path v w s) ≤ N.rate v w * (∫ r in s..t, f (N.path v w r)) + F (N.path v w t) := by
  obtain ⟨F, _, hF⟩ := N.extend_with_vertices f hf P hp
  exact ⟨F, hF⟩

end GNRS.Trace.Network

#print axioms GNRS.Trace.Network.integral_reverse
#print axioms GNRS.Trace.Network.length_symm
#print axioms GNRS.Trace.Network.glue
#print axioms GNRS.Trace.Network.extend_with_vertices
#print axioms GNRS.Trace.Network.extend
