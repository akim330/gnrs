import Proofs.Combinatorics.GNRSEdgeWalks
import Proofs.Combinatorics.GNRSDirected

/-!
# The two nonnegative costs on the same traced paths

In §7 of `Research/GNRSChangingLengths.md` use one of `ds` and
`ds - dh`. The trace already stores `ds` and `ds - 1.001 dh`, so no
additional path representation is necessary. An exact linear combination
of its two functionals removes the extra reward. This keeps the same
admissible subwalks, including all interior turns.
-/

noncomputable section
namespace GNRS.Trace
open SimpleGraph Changing

variable {X V : Type*} [MetricSpace X] {G : SimpleGraph V}

namespace Data

/-- With `dir = true` charge twice for descent and zero for ascent.
With `dir = false` charge ordinary length. -/
def payment (p : Data X) (dir : Bool) : C(X, ℝ) →ₗ[ℝ] ℝ :=
  if dir then (1 / 1001 : ℝ) • p.ds + (1000 / 1001 : ℝ) • p.cost else p.ds

lemma payment_join (p q : Data X) (dir : Bool) (f : C(X, ℝ)) :
    (p.join q).payment dir f = p.payment dir f + q.payment dir f := by
  cases dir <;> simp [payment, cost, join]
  ring

lemma payment_stop (x : X) (dir : Bool) (f : C(X, ℝ)) : (stop x).payment dir f = 0 := by
  cases dir <;> simp [payment, stop, cost]

end Data

namespace Network
variable (N : Network X V G)

/-- Density per unit of weighted arclength, always in [0,2]. -/
def tariff (dir : Bool) (v w : V) : ℝ :=
  if dir then (if N.height v < N.height w then 0 else 2) else 1

lemma tariff_bounds (dir : Bool) (v w : V) :
    0 ≤ N.tariff dir v w ∧ N.tariff dir v w ≤ 2 := by
  unfold tariff
  split_ifs <;> norm_num

/-- Integrated price on a whole edge. -/
def price (dir : Bool) (m : V → V → ℝ) : V → V → ℝ :=
  if dir then directed N.height m else m

lemma price_eq (dir : Bool) (m : V → V → ℝ) (v w : V) :
    N.price dir m v w = N.tariff dir v w * m v w := by
  unfold price
  cases dir <;> simp [directed, tariff, ite_mul]

lemma payment_arc (dir : Bool) (v w : V) (e : G.Adj v w) (s t : ℝ) (f : C(X, ℝ)) :
    (arc (N.path v w) (N.lip v w e) (N.rate v w) s t).payment dir f =
      N.tariff dir v w * (∫ a in s..t, f (N.path v w a)) := by
  cases dir
  · simp [Data.payment, arc_ds, tariff]
  · simp only [Data.payment, ite_true, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      arc_ds, arc_cost, tariff, rate]
    split <;> ring

/-- Both functionals are positive on the full ball reached by the trace.
The upper bound two is the one required in (17). -/
theorem payment_bound (dir : Bool) {p : Data X} (hp : Valid N.Piece p)
    (f : C(X, ℝ)) (hf : ∀ y, dist p.src y ≤ p.len → 0 ≤ f y) :
    0 ≤ p.payment dir f ∧ p.payment dir f ≤ 2 * p.ds f := by
  induction hp with
  | stop => rw [Data.payment_stop]; simp [Data.stop]
  | @step p h =>
    have hn := (N.piece_bounds _ h).mono 0 f hf
    rw [map_zero] at hn
    obtain ⟨v, w, e, s, t, _, _, _, rfl⟩ := h
    rw [N.payment_arc dir v w e]
    rw [arc_ds] at hn ⊢
    exact ⟨mul_nonneg (N.tariff_bounds dir v w).1 hn,
      mul_le_mul_of_nonneg_right (N.tariff_bounds dir v w).2 hn⟩
  | @join p q hp hq e a b =>
    have ep := (hp.bounds N.piece_bounds).endpoint
    have eq := (hq.bounds N.piece_bounds).endpoint
    have hp' := a fun y hy => hf y (hy.trans (le_add_of_nonneg_right (dist_nonneg.trans eq)))
    have hq' := b fun y hy => hf y (by
      rw [← e] at hy
      exact (dist_triangle _ _ _).trans (add_le_add ep hy))
    rw [Data.payment_join, Data.join, LinearMap.add_apply, mul_add]
    exact ⟨add_nonneg hp'.1 hq'.1, add_le_add hp'.2 hq'.2⟩

/-- The unweighted primitive is the original height for the directed
cost and the zero function for the symmetric cost. -/
def primitive (dir : Bool) : X → ℝ := if dir then N.h else 0

lemma payment_one (dir : Bool) {p : Data X} (hp : Valid N.Piece p) :
    p.payment dir 1 = p.len - (N.primitive dir p.dst - N.primitive dir p.src) := by
  have b := hp.bounds N.piece_bounds
  cases dir
  · simp [Data.payment, primitive, b.one]
  · simp only [Data.payment, primitive, ite_true, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul, b.signed, b.one, reward]
    ring

/-- The same shortest traces and the same subwalk relation work for
both costs. The entire price now belongs to the positive part. -/
def measured (hg : Geodesic N.Piece) (dir : Bool) :
    Walks X {p // Valid N.Piece p} where
  src := (N.system hg).src
  dst := (N.system hg).dst
  len := (N.system hg).len
  endpoint := (N.system hg).endpoint
  shortest := (N.system hg).shortest
  ds := (N.system hg).ds
  plus p := p.val.payment dir
  minus _ := 0
  ω p := p.val.payment dir
  decompose _ _ := (sub_zero _).symm
  ds_one := (N.system hg).ds_one
  H := N.primitive dir
  ω_one p := N.payment_one dir p.property
  ds_mono := (N.system hg).ds_mono
  plus_le := by
    intro p f g h
    have diff := N.payment_bound dir p.property (g - f) (fun y hy => sub_nonneg.mpr (h y hy).1)
    have hi := N.payment_bound dir p.property g (fun y hy => (h y hy).2)
    have le := diff.1
    rw [map_sub] at le
    change p.val.payment dir f ≤ 3 * p.val.ds g
    linarith only [le, hi.1, hi.2]
  minus_le := by
    intro p f g h
    have hn := (N.system hg).ds_mono p 0 g (fun y hy => (h y hy).2)
    rw [map_zero] at hn
    exact mul_nonneg (by norm_num) hn
  subwalk := (N.system hg).subwalk
  replace := by
    rintro ⟨q, _⟩ ⟨p, _⟩ ⟨u, hu⟩ ⟨l, r, hl, hr, h₁, h₂, hp⟩ hx hy
    change u.src = q.src at hx
    change u.dst = q.dst at hy
    have hv := (hl.join hu (h₁.trans hx.symm)).join hr (hy.trans h₂)
    change p = (l.join q).join r at hp
    subst p
    refine ⟨⟨_, hv⟩, rfl, rfl, ?_⟩
    intro f
    change ((l.join u).join r).payment dir f + q.payment dir f =
      ((l.join q).join r).payment dir f + u.payment dir f
    simp only [Data.payment_join]
    ring

theorem measured_param (hg : Geodesic N.Piece) (dir : Bool)
    (p : {p // Valid N.Piece p}) : ∃ Q, (N.measured hg dir).Parametrized p Q := by
  obtain ⟨Q, hp⟩ := N.parametrized hg p
  exact ⟨Q, hp.left, hp.right, hp.subinterval, hp.ds⟩

/-- Evaluate all three lengths of a vertex walk with a single trace. -/
theorem payments (dir : Bool) (f : C(X, ℝ)) {v w : V} (p : G.Walk v w) :
    ∃ q : Data X, Valid N.Piece q ∧ q.src = N.pt v ∧ q.dst = N.pt w ∧
      q.len = Signed.cost N.len p ∧ q.ds f = Signed.cost (N.length f) p ∧
      q.payment dir f = Signed.cost (N.price dir (N.length f)) p := by
  induction p with
  | nil =>
    exact ⟨Data.stop _, .stop _, rfl, rfl, rfl, rfl, Data.payment_stop _ _ _⟩
  | @cons v u w e p ih =>
    obtain ⟨q, hq, ha, hb, hl, hd, hc⟩ := ih
    let t := arc (N.path v u) (N.lip v u e) (N.rate v u) 0 (N.len v u)
    have h : Valid N.Piece t :=
      .step ⟨v, u, e, 0, N.len v u, le_rfl, (N.pos _ _ e).le, le_rfl, rfl⟩
    refine ⟨t.join q, h.join hq ((N.finish v u e).trans ha.symm), N.start v u e, hb,
      ?_, congrArg (N.length f v u + ·) hd, ?_⟩
    · change N.len v u - 0 + q.len = _
      rw [sub_zero, hl, Signed.cost_cons]
    · rw [Data.payment_join, hc, Signed.cost_cons, N.price_eq]
      exact congrArg (· + _) (N.payment_arc dir v u e _ _ f)

#print axioms GNRS.Trace.Data.payment_join
#print axioms GNRS.Trace.Data.payment_stop
#print axioms tariff_bounds
#print axioms price_eq
#print axioms payment_arc
#print axioms payment_bound
#print axioms payment_one
#print axioms measured
#print axioms measured_param
#print axioms payments

end Network
end GNRS.Trace
