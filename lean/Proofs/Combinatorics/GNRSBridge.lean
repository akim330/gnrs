import Proofs.Combinatorics.GNRSPayments

/-!
# Comparing graph distances with all partial-edge competitors

A feasible vertex potential gives a lower bound on the cost of every
finite graph walk. To retain the same lower bound even with turns inside
edges, interpolate the potential by a maximum of two lower bounds. Use
the accumulated price in each direction. The formula is unchanged under
reversing the chart, including when one direction is free.
-/

noncomputable section
namespace GNRS.Trace.Network
open SimpleGraph Changing

variable {X V : Type*} [MetricSpace X] {G : SimpleGraph V} (N : Network X V G)
  (dir : Bool) (f : C(X, ℝ)) (P : V → ℝ) {v w : V} {s t : ℝ}

/-- Lower bounds from the starting and finishing endpoints of one edge. -/
def bridge (v w : V) (s : ℝ) : ℝ :=
  max (P v - N.tariff dir v w * (∫ a in (0 : ℝ)..s, f (N.path v w a)))
    (P w - N.tariff dir w v * (∫ a in s..N.len v w, f (N.path v w a)))

lemma bridge_reverse (e : G.Adj v w) (hs : s ∈ Set.Icc 0 (N.len v w)) :
    N.bridge dir f P v w s = N.bridge dir f P w v (N.len v w - s) := by
  rw [bridge, bridge,
    N.integral_reverse f v w e 0 s le_rfl hs.1 hs.2,
    N.integral_reverse f v w e s _ hs.1 hs.2 le_rfl, sub_self, sub_zero,
    max_comm, N.symm _ _ e]

lemma bridge_start
    (hp : ∀ v w, G.Adj v w → P v ≤ N.price dir (N.length f) v w + P w)
    (e : G.Adj v w) : N.bridge dir f P v w 0 = P v := by
  rw [bridge, intervalIntegral.integral_same, mul_zero, sub_zero]
  apply max_eq_left
  have h := hp w v e.symm
  rw [price_eq, ← N.length_symm f v w e] at h
  change P w - N.tariff dir w v * N.length f v w ≤ P v
  linarith only [h]

lemma bridge_finish
    (hp : ∀ v w, G.Adj v w → P v ≤ N.price dir (N.length f) v w + P w)
    (e : G.Adj v w) : N.bridge dir f P v w (N.len v w) = P w := by
  rw [N.bridge_reverse dir f P e ⟨(N.pos v w e).le, le_rfl⟩, sub_self,
    N.bridge_start dir f P hp e.symm]

/-- The first bound changes exactly by the forward cost. The second
changes by the opposite cost with reversed sign. -/
lemma bridge_inc (hf : ∀ x, 0 < f x) (e : G.Adj v w) (hst : s ≤ t) :
    N.bridge dir f P v w s ≤ N.tariff dir v w * (∫ a in s..t, f (N.path v w a)) +
      N.bridge dir f P v w t := by
  have hc : Continuous (fun r => f (N.path v w r)) := f.continuous.comp (N.lip v w e).continuous
  have hd : 0 ≤ ∫ r in s..t, f (N.path v w r) :=
    intervalIntegral.integral_nonneg hst fun _ _ => (hf _).le
  rw [bridge, bridge, ← max_add_add_left,
    ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 s)
      (hc.intervalIntegrable s t),
    ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable s t)
      (hc.intervalIntegrable t (N.len v w))]
  apply max_le_max
  · linarith only
  · linarith only [mul_nonneg (N.tariff_bounds dir v w).1 hd,
      mul_nonneg (N.tariff_bounds dir w v).1 hd]

/-- Glue the bridges using the unique open-edge chart. Endpoint
compatibility and reversal give the formula in either orientation. -/
theorem bridge_extension (hf : ∀ x, 0 < f x)
    (hp : ∀ v w, G.Adj v w → P v ≤ N.price dir (N.length f) v w + P w) :
    ∃ F : X → ℝ, (∀ v, F (N.pt v) = P v) ∧ ∀ p : Data X, Valid N.Piece p →
      F p.src ≤ p.payment dir f + F p.dst := by
  choose F hF uF using N.glue P (N.bridge dir f P)
  have vertex : ∀ v, F (N.pt v) = P v := fun v => hF _ v rfl
  have along (v w : V) (e : G.Adj v w) (s : ℝ) (hs : s ∈ Set.Icc 0 (N.len v w)) :
      F (N.path v w s) = N.bridge dir f P v w s := by
    rcases hs.1.eq_or_lt with h | h
    · rw [← h, N.start v w e, vertex, N.bridge_start dir f P hp e]
    rcases hs.2.eq_or_lt with ht | ht
    · rw [ht, N.finish v w e, vertex, N.bridge_finish dir f P hp e]
    have pos := N.pos v w e
    rw [N.tight v w e] at pos
    have hne : N.height w ≠ N.height v := sub_ne_zero.mp (abs_pos.mp pos)
    rcases hne.symm.lt_or_gt with up | down
    · exact uF _ v w e up s ⟨h, ht⟩ rfl
    · rw [N.bridge_reverse dir f P e hs, N.reverse v w e s hs]
      exact uF _ w v e.symm down _
        ⟨sub_pos.mpr ht, (sub_lt_self _ h).trans_eq (N.symm _ _ e)⟩ rfl
  refine ⟨F, vertex, ?_⟩
  intro p h
  induction h with
  | stop =>
    rw [Data.payment_stop, zero_add]
    exact le_rfl
  | step h =>
    obtain ⟨v, w, e, s, t, hs, hst, ht, rfl⟩ := h
    rw [N.payment_arc dir v w e]
    change F (N.path v w s) ≤ _ + F (N.path v w t)
    rw [along v w e s ⟨hs, hst.trans ht⟩, along v w e t ⟨hs.trans hst, ht⟩]
    exact N.bridge_inc dir f P hf e hst
  | @join p q _ _ e a b =>
    rw [e] at a
    rw [Data.payment_join, add_assoc]
    exact a.trans (add_le_add_right b _)

/-- Positivity of the integrated lengths comes from positivity at
every point, including in a refined edge interval. -/
lemma weighted_lengths (hf : ∀ x, 0 < f x) : Problem.Lengths G (N.length f) where
  pos v w e := intervalIntegral.intervalIntegral_pos_of_pos
    ((f.continuous.comp (N.lip v w e).continuous).intervalIntegrable _ _)
    (fun _ => hf _) (N.pos v w e)
  symm := N.length_symm f

variable [Fintype V] (gc : G.Connected)
include gc

theorem price_shortest (hf : ∀ x, 0 < f x) (v w : V) :
    ∃ p : G.Walk v w, Signed.Minimizes (N.price dir (N.length f)) p := by
  cases dir
  · exact (N.weighted_lengths f hf).shortest gc v w
  · exact directed_shortest gc (N.weighted_lengths f hf) N.height v w

/-- The minimal price of remaining at the destination is zero. -/
lemma price_self (hf : ∀ x, 0 < f x) (w : V) :
    Problem.distance G (N.price dir (N.length f)) w w = 0 := by
  cases dir
  · exact (N.weighted_lengths f hf).dist_zero gc w
  · exact directed_dist_self gc (N.weighted_lengths f hf) N.height w

/-- The choice of destination determines a feasible potential. The
bridge proves its lower bound against arbitrary interior turns. -/
theorem payment_competitor (hf : ∀ x, 0 < f x)
    {p : Data X} (hp : Valid N.Piece p) (hs : p.src = N.pt v) (ht : p.dst = N.pt w) :
    Problem.distance G (N.price dir (N.length f)) v w ≤ p.payment dir f := by
  let P := fun x => Problem.distance G (N.price dir (N.length f)) x w
  have feasible (x y : V) (e : G.Adj x y) :
      P x ≤ N.price dir (N.length f) x y + P y := by
    obtain ⟨a, ha⟩ := N.price_shortest dir f gc hf x w
    obtain ⟨b, hb⟩ := N.price_shortest dir f gc hf y w
    unfold P
    rw [Problem.distance_eq ha, Problem.distance_eq hb]
    exact ha (.cons e b)
  obtain ⟨F, hF, h⟩ := N.bridge_extension dir f P hf feasible
  have le := h _ hp
  have zero : P w = 0 := N.price_self dir f gc hf w
  rw [hs, ht, hF, hF, zero, add_zero] at le
  exact le

/-- Every vertex minimizer remains optimal when all piecewise walks
are admitted. The trace records its endpoints, original length,
weighted length and price simultaneously. -/
theorem measured_min (hg : Geodesic N.Piece) (S : Scales X)
    {p : G.Walk v w} (hp : Signed.Minimizes (N.price dir (N.length S.weight)) p) :
    ∃ q, (N.measured hg dir).Minimizes S q ∧ q.val.src = N.pt v ∧ q.val.dst = N.pt w ∧
      q.val.len = Signed.cost N.len p ∧ q.val.ds S.weight = Signed.cost (N.length S.weight) p ∧
      q.val.payment dir S.weight = Problem.distance G (N.price dir (N.length S.weight)) v w := by
  obtain ⟨q, hq, hs, ht, hl, hd, hc⟩ := N.payments dir S.weight p
  have eq := hc.trans (Problem.distance_eq hp).symm
  refine ⟨⟨q, hq⟩, ?_, hs, ht, hl, hd, eq⟩
  intro u hu hv
  have hu' : u.val.src = q.src := hu
  have hv' : u.val.dst = q.dst := hv
  exact eq.le.trans (N.payment_competitor dir _ gc (fun x =>
    mul_pos (Real.exp_pos _) (Real.exp_pos _)) u.property (hu'.trans hs) (hv'.trans ht))

#print axioms bridge_reverse
#print axioms bridge_start
#print axioms bridge_finish
#print axioms bridge_inc
#print axioms bridge_extension
#print axioms weighted_lengths
#print axioms price_shortest
#print axioms price_self
#print axioms payment_competitor
#print axioms measured_min

end GNRS.Trace.Network
