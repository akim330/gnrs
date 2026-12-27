import Proofs.Combinatorics.GNRSEdgeExtend
import Proofs.Combinatorics.GNRSArc
import Proofs.Combinatorics.GNRSTraceSystem
import Proofs.Combinatorics.GNRSTraceJoin

/-!
# From a finite graph to walks with partial edges

The admissible elementary pieces are arbitrary forward subintervals of
either directed copy of an edge. The reverse copy makes turns possible at
every interior point. A finite graph walk has a realization whose length,
weighted length and signed cost are exactly its three finite sums.
-/

noncomputable section
namespace GNRS.Trace.Network
open SimpleGraph Changing

variable {X V : Type*} [MetricSpace X] {G : SimpleGraph V} (N : Network X V G)

/-- Oriented subintervals of the given edges, including degenerate ones. -/
def Piece (p : Data X) : Prop :=
  ∃ v w, ∃ e : G.Adj v w, ∃ s t, 0 ≤ s ∧ s ≤ t ∧ t ≤ N.len v w ∧
    p = arc (N.path v w) (N.lip v w e) (N.rate v w) s t

/-- The height primitive for the cost with a small reward for ascent. -/
def reward (x : X) : ℝ := 1001 / 1000 * N.h x

lemma piece_bounds (p : Data X) (hp : N.Piece p) : Bounds N.reward p := by
  obtain ⟨v, w, e, s, t, hs, hst, ht, rfl⟩ := hp
  apply arc_bounds _ _ _ _ _ hst
  · unfold rate
    split <;> norm_num
  · unfold rate
    split <;> norm_num
  · have a := N.slope v w e s ⟨hs, hst.trans ht⟩
    have b := N.slope v w e t ⟨hs.trans hst, ht⟩
    unfold reward rate height
    split <;> rename_i h <;> simp only [h, ite_true, ite_false] at a b <;> linarith only [a,b]

lemma piece_runs (p : Data X) (hp : N.Piece p) : ∃ Q, Runs N.Piece p Q := by
  obtain ⟨v, w, e, s, t, hs, hst, ht, rfl⟩ := hp
  exact arc_runs _ _ _ _ _ hst fun x y hx hxy hy =>
    ⟨v, w, e, x, y, hs.trans hx, hxy, hy.trans ht, rfl⟩

/-- Walks allowing turns in the open edges. The only property of
the metric used in addition to the edge charts is attainment of
original distances by finite concatenations. -/
def system (hg : Geodesic N.Piece) : Walks X {p // Valid N.Piece p} :=
  walks N.Piece N.reward N.piece_bounds hg

theorem parametrized (hg : Geodesic N.Piece) (p : {p // Valid N.Piece p}) :
    ∃ Q, (N.system hg).Parametrized p Q :=
  parametrize N.piece_bounds hg (fun _ hp => hp.runs N.piece_runs) p

/-- Evaluate the cost of a complete edge in the two conventions. -/
lemma full_cost (f : C(X, ℝ)) (v w : V) (e : G.Adj v w) :
    (arc (N.path v w) (N.lip v w e) (N.rate v w) 0 (N.len v w)).cost f =
      Signed.signed N.height (N.length f) v w := by
  rw [arc_cost]
  unfold rate Signed.signed length
  split <;> ring

/-- Realize an entire finite graph walk. Each induction step prepends a
complete edge interval with the orientation specified by the graph walk. -/
theorem realize (f : C(X, ℝ)) {v w : V} (p : G.Walk v w) :
    ∃ q : Data X, Valid N.Piece q ∧ q.src = N.pt v ∧ q.dst = N.pt w ∧
      q.len = Signed.cost N.len p ∧ q.ds f = Signed.cost (N.length f) p ∧
      q.cost f = Signed.cost (Signed.signed N.height (N.length f)) p := by
  induction p with
  | nil =>
    exact ⟨Data.stop _, .stop _, rfl, rfl, rfl, rfl, by simp [Data.stop, Data.cost]⟩
  | @cons v u w e p ih =>
    obtain ⟨q, hq, hsrc, hdst, hl, hds, hcost⟩ := ih
    let r := arc (N.path v u) (N.lip v u e) (N.rate v u) 0 (N.len v u)
    have hr : Valid N.Piece r :=
      .step ⟨v, u, e, 0, N.len v u, le_rfl, (N.pos _ _ e).le, le_rfl, rfl⟩
    have eq : r.dst = q.src := (N.finish v u e).trans hsrc.symm
    refine ⟨r.join q, hr.join hq eq, N.start v u e, hdst, ?_, ?_, ?_⟩
    · change N.len v u - 0 + q.len = _
      rw [sub_zero, hl, Signed.cost_cons]
    · exact congrArg (N.length f v u + ·) hds
    · rw [Signed.cost_cons, ← hcost, ← N.full_cost f v u e]
      change (r.join q).cost f = r.cost f + q.cost f
      simp only [Data.cost, Data.join, LinearMap.sub_apply, LinearMap.add_apply]
      ring

/-- Any minimizing closed walk rules out negative cycles anywhere
in its component. Access and return cost a fixed amount, whereas
repetition would save an unbounded amount. -/
theorem no_negative (gc : G.Connected) {c : V → V → ℝ} {v : V}
    {p : G.Walk v v} (hp : Signed.Minimizes c p) (r : Signed.ShortReturn G) :
    0 ≤ Signed.cost c r.walk := by
  by_contra! hbad
  obtain ⟨a⟩ := gc.preconnected v r.1
  obtain ⟨b⟩ := gc.preconnected r.1 v
  have hpos := neg_pos.mpr hbad
  obtain ⟨n, hn⟩ := exists_nat_gt
    ((Signed.cost c a + Signed.cost c b - Signed.cost c p) / (-Signed.cost c r.walk))
  have h := hp (a.append ((Signed.repeatWalk r.walk n).append b))
  rw [Signed.cost_append, Signed.cost_append, Signed.cost_repeatWalk] at h
  linarith only [h, (div_lt_iff₀ hpos).mp hn]

/-- A feasible potential on vertices extends over all the closed
edge intervals. The subarc inequalities then telescope at every
join, including a reversal inside an edge. -/
theorem cost_nonneg [Fintype V] (gc : G.Connected) (f : C(X, ℝ)) (hf : ∀ x, 0 < f x)
    (h : ∀ r : Signed.ShortReturn G,
      0 ≤ Signed.cost (Signed.signed N.height (N.length f)) r.walk)
    {q : Data X} (hq : Valid N.Piece q) (he : q.src = q.dst) : 0 ≤ q.cost f := by
  obtain ⟨P, hp⟩ := Signed.min_potential gc _ h
  obtain ⟨F, hF⟩ := N.extend f hf P hp
  suffices F q.src ≤ q.cost f + F q.dst by
    rw [he] at this
    linarith only [this]
  clear he
  induction hq with
  | stop x => simp [Data.cost, Data.stop]
  | step a =>
    obtain ⟨v, w, e, s, t, hs, hst, ht, rfl⟩ := a
    rw [arc_cost]
    exact hF v w e s t hs hst ht
  | @join p q _ _ e h₁ h₂ =>
    change F p.src ≤ (p.join q).cost f + F q.dst
    rw [e] at h₁
    have eq : (p.join q).cost f = p.cost f + q.cost f := by
      simp only [Data.cost, Data.join, LinearMap.sub_apply, LinearMap.add_apply]
      ring
    linarith only [eq, h₁, h₂]

/-- A finite closed minimizer remains minimizing with all interior
turns permitted. Its two unsigned lengths agree with the finite sums. -/
theorem minimizing [Fintype V] (gc : G.Connected) (hg : Geodesic N.Piece)
    (S : Scales X) {v : V} {p : G.Walk v v}
    (hp : Signed.Minimizes (Signed.signed N.height (N.length S.weight)) p) :
    ∃ q, (N.system hg).Minimizes S q ∧ (N.system hg).len q = Signed.cost N.len p ∧
      (N.system hg).ds q S.weight = Signed.cost (N.length S.weight) p := by
  obtain ⟨q, hq, ha, hb, hl, hd, hc⟩ := N.realize S.weight p
  refine ⟨⟨q,hq⟩, ?_, hl, hd⟩
  intro u hu hv
  change q.cost S.weight ≤ u.val.cost S.weight
  have hu' : u.val.src = q.src := hu
  have hv' : u.val.dst = q.dst := hv
  have hu₀ : u.val.src = u.val.dst :=
    (hu'.trans ha).trans (hv'.trans hb).symm
  have hw : ∀ x, 0 < S.weight x := fun x => mul_pos (Real.exp_pos _) (Real.exp_pos _)
  rw [hc]
  exact (hp .nil).trans (N.cost_nonneg gc S.weight hw (no_negative gc hp) u.property hu₀)

#print axioms piece_bounds
#print axioms piece_runs
#print axioms system
#print axioms parametrized
#print axioms full_cost
#print axioms realize
#print axioms no_negative
#print axioms cost_nonneg
#print axioms minimizing

end GNRS.Trace.Network
