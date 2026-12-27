import Mathlib.Combinatorics.SimpleGraph.Walk.Counting
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Signed costs on a graph with a prescribed height

This file proves the last part of §6 of Research/GNRSChangingLengths.md.
The input estimate concerns the loss of length on **minimizing** closed
walks for a continuous family of signed costs. Arbitrary repetition at the
first zero cost removes the additive error in the loss estimate.

The resulting vertex potential has increments of the original signs,
between 1/1000 and 2001/1000 times the new edge lengths in magnitude.
There is no assumption that the new lengths are differences of a potential.

Mathlib's `SimpleGraph.Walk.IsPath.takeUntil` and `dropUntil` give the two
simple pieces at a visit, and `SimpleGraph.Path.instFintype` supplies the
finite set for minimization. The signed objective and the argument about
its zero-cost returns are local to this file.
-/

noncomputable section
open SimpleGraph

namespace GNRS.Signed

universe u

variable {V : Type u} {G : SimpleGraph V} {x y z : V}

/-- Sum an oriented edge cost on a walk. We allow negative costs. -/
def cost (c : V → V → ℝ) : {x y : V} → G.Walk x y → ℝ
  | _, _, .nil => 0
  | x, _, @Walk.cons _ _ _ y _ _ p => c x y + cost c p

@[simp] theorem cost_nil (c : V → V → ℝ) : cost c (.nil : G.Walk x x) = 0 := rfl

@[simp] theorem cost_cons (c : V → V → ℝ) (e : G.Adj x y) (p : G.Walk y z) :
    cost c (.cons e p) = c x y + cost c p := rfl

/-- Splitting a walk is legitimate for any directed cost, even a signed one. -/
theorem cost_append (c : V → V → ℝ) (p : G.Walk x y) (q : G.Walk y z) :
    cost c (p.append q) = cost c p + cost c q := by
  induction p with
  | nil => simp
  | cons _ _ ih => simp [ih, add_assoc]

/-- A walk competing against all walks with the same endpoints. -/
def Minimizes (c : V → V → ℝ) (p : G.Walk x y) : Prop :=
  ∀ q : G.Walk x y, cost c p ≤ cost c q

/-- A first edge and a simple path back. This includes a single edge
traversed twice in opposite directions. -/
abbrev ShortReturn (G : SimpleGraph V) :=
  Σ x : V, Σ y : V, {_q : G.Path y x // G.Adj x y}

/-- The walk associated to a return. -/
def ShortReturn.walk (r : ShortReturn G) : G.Walk r.1 r.1 :=
  .cons r.2.2.property r.2.2.val.val

/-- Erase signed returns by reducing the tail first. If the start is
still visited, the next return in the reduced walk has a simple tail. -/
theorem reduce_cost (c : V → V → ℝ)
    (h : ∀ r : ShortReturn G, 0 ≤ cost c r.walk) (p : G.Walk x y) :
    ∃ q : G.Walk x y, q.IsPath ∧ cost c q ≤ cost c p := by
  classical
  induction p with
  | nil => exact ⟨.nil, Walk.IsPath.nil, le_rfl⟩
  | @cons x y z hxy _ ih =>
    obtain ⟨q, hq, hcost⟩ := ih
    by_cases hx : x ∈ q.support
    · -- The return to x costs at least zero. Its deletion can only help.
      refine ⟨q.dropUntil x hx, hq.dropUntil hx, ?_⟩
      have hret := h ⟨x, y, ⟨⟨q.takeUntil x hx, hq.takeUntil hx⟩, hxy⟩⟩
      change 0 ≤ c x y + cost c (q.takeUntil x hx) at hret
      have hsplit := cost_append c (q.takeUntil x hx) (q.dropUntil x hx)
      rw [q.take_spec hx] at hsplit
      rw [cost_cons]
      linarith
    · exact ⟨.cons hxy q, (Walk.cons_isPath_iff ..).mpr ⟨hq, hx⟩,
        add_le_add_right hcost _⟩

/-- Nonnegativity on the finite test set rules out every negative cycle. -/
theorem closed_nonneg (c : V → V → ℝ)
    (h : ∀ r : ShortReturn G, 0 ≤ cost c r.walk) (p : G.Walk x x) :
    0 ≤ cost c p := by
  obtain ⟨q, hq, hle⟩ := reduce_cost c h p
  rwa [(Walk.isPath_iff_nil.mp hq).eq_nil, cost_nil] at hle

/-- A minimizing walk exists between any two vertices of a finite
connected graph whose returns cost at least zero. -/
theorem has_min [Fintype V] (gc : G.Connected) (c : V → V → ℝ)
    (h : ∀ r : ShortReturn G, 0 ≤ cost c r.walk) (x y : V) :
    ∃ p : G.Walk x y, Minimizes c p := by
  classical
  obtain ⟨p, hp⟩ := gc.preconnected.exists_isPath x y
  have hs : (Finset.univ : Finset (G.Path x y)).Nonempty :=
    ⟨⟨p, hp⟩, Finset.mem_univ _⟩
  obtain ⟨m, _, hm⟩ := Finset.exists_min_image _ (fun u : G.Path x y => cost c u.val) hs
  refine ⟨m.val, fun q => ?_⟩
  obtain ⟨u, hu, hle⟩ := reduce_cost c h q
  exact (hm ⟨u, hu⟩ (Finset.mem_univ _)).trans hle

/-- A return can be repeated arbitrarily many times, retaining both endpoints. -/
def repeatWalk (p : G.Walk x x) : ℕ → G.Walk x x
  | 0 => .nil
  | n+1 => p.append (repeatWalk p n)

theorem cost_repeatWalk (c : V → V → ℝ) (p : G.Walk x x) (n : ℕ) :
    cost c (repeatWalk p n) = n * cost c p := by
  induction n with
  | zero => simp [repeatWalk]
  | succ n ih => rw [repeatWalk, cost_append, ih, Nat.cast_succ]; ring

/-- On a zero-cost return, an additive error for minimizing walks can
be eliminated even when it depends on the graph and the cost parameter. -/
theorem remove_error (c len short : V → V → ℝ) (E : ℝ)
    (hn : ∀ r : ShortReturn G, 0 ≤ cost c r.walk)
    (bound : ∀ (v : V) (p : G.Walk v v), Minimizes c p →
      cost len p - cost short p ≤ cost len p / 4 + E)
    (p : G.Walk x x) (hz : cost c p = 0) :
    cost len p - cost short p ≤ cost len p / 4 := by
  by_contra! h
  let gap := cost len p - cost short p - cost len p / 4
  have hgap : 0 < gap := sub_pos.mpr h
  obtain ⟨n, hn'⟩ := exists_nat_gt (E / gap)
  have hlarge := (div_lt_iff₀ hgap).mp hn'
  -- Every repetition minimizes amongst all walks from x to itself.
  have hmin : Minimizes c (repeatWalk p n) := by
    intro q
    rw [cost_repeatWalk, hz, mul_zero]
    exact closed_nonneg c hn q
  have hsmall := bound x _ hmin
  simp only [cost_repeatWalk] at hsmall
  unfold gap at hlarge
  linarith

/-- Each oriented edge cost varies continuously during the change of lengths. -/
theorem continuous_cost (c : ℝ → V → V → ℝ)
    (hc : ∀ v w, G.Adj v w → Continuous fun t => c t v w) (p : G.Walk x y) :
    Continuous fun t => cost (c t) p := by
  induction p with
  | nil => exact continuous_const
  | cons e _ ih => exact (hc _ _ e).add ih

/-- The minimum over a finite list cannot become nonpositive unless at
some parameter the entire list is nonnegative and one entry vanishes. -/
private theorem first_contact {ι : Type*} [Fintype ι] (c : ι → ℝ → ℝ)
    (hc : ∀ i, Continuous (c i)) (hzero : ∀ i, 0 < c i 0)
    {T : ℝ} (hT : 0 ≤ T)
    (hstrict : ∀ t ∈ Set.Icc (0 : ℝ) T, (∀ i, 0 ≤ c i t) → ∀ i, c i t ≠ 0) :
    ∀ i, 0 < c i T := by
  intro i
  by_contra! hbad
  have hu : (Finset.univ : Finset ι).Nonempty := ⟨i, Finset.mem_univ _⟩
  let m := fun t => Finset.univ.inf' hu (fun j => c j t)
  have hm : Continuous m := Continuous.finset_inf'_apply (f := c) hu (fun j _ => hc j)
  have hm₀ : 0 ≤ m 0 := Finset.le_inf' _ _ (fun j _ => (hzero j).le)
  have hmT : m T ≤ 0 :=
    (Finset.inf'_le (fun j => c j T) (Finset.mem_univ i)).trans hbad
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc' hT hm.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (m T) (m 0) from ⟨hmT, hm₀⟩)
  have hnon : ∀ j, 0 ≤ c j t := by
    intro j
    rw [← he]
    exact Finset.inf'_le (fun k => c k t) (Finset.mem_univ j)
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' hu (fun k => c k t)
  exact hstrict t ht hnon j (hj.symm.trans he)

/-- The signed form ν(ds − (1+1/1000) dh) evaluated on a subdivision
edge of discounted length `m v w`. The height is tight on the old edges. -/
def signed (h : V → ℝ) (m : V → V → ℝ) (v w : V) : ℝ :=
  if h v < h w then -(m v w / 1000) else 2001 * m v w / 1000

/-- On a single edge the possible loss in signed cost is at most
three times the loss in unsigned length. -/
private theorem signed_edge {h : V → ℝ} {len m : V → V → ℝ}
    (ht : len x y = |h y - h x|) (hle : m x y ≤ len x y) :
    len x y - (1001/1000) * (h y - h x) - 3 * (len x y - m x y) ≤
      signed h m x y := by
  unfold signed
  split
  · rename_i hu
    rw [abs_of_pos (sub_pos.mpr hu)] at ht
    linarith
  · rename_i hu
    rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_gt hu))] at ht
    linarith

/-- The height terms telescope, so the signed cost on a closed walk
is at least the old length minus three times the length lost. -/
theorem signed_cost_lower {h : V → ℝ} {len m : V → V → ℝ}
    (ht : ∀ v w, G.Adj v w → len v w = |h w - h v|)
    (hle : ∀ v w, G.Adj v w → m v w ≤ len v w) (p : G.Walk x y) :
    cost len p - (1001/1000) * (h y - h x) - 3 * (cost len p - cost m p) ≤
      cost (signed h m) p := by
  induction p with
  | nil => simp
  | @cons x y z e p ih =>
    rw [cost_cons, cost_cons, cost_cons]
    linarith [signed_edge (ht x y e) (hle x y e)]

/-- A return in the test set always uses at least its first edge. -/
theorem return_pos {len : V → V → ℝ}
    (hp : ∀ v w, G.Adj v w → 0 < len v w) (r : ShortReturn G) :
    0 < cost len r.walk := by
  have aux {v w : V} (p : G.Walk v w) : 0 ≤ cost len p := by
    induction p with
    | nil => exact le_rfl
    | cons e _ ih => exact add_nonneg (hp _ _ e).le ih
  exact add_pos_of_pos_of_nonneg (hp _ _ r.2.2.property) (aux r.2.2.val.val)

/-- The loss estimate is only needed on minimizing closed walks. The
constant error may depend on t, but cannot depend on the particular walk. -/
def LossControl (G : SimpleGraph V) (len : V → V → ℝ) (h : V → ℝ)
    (m : ℝ → V → V → ℝ) (T : ℝ) : Prop :=
  ∀ t ∈ Set.Icc (0 : ℝ) T, ∃ E : ℝ, ∀ (v : V) (p : G.Walk v v),
    Minimizes (signed h (m t)) p → cost len p - cost (m t) p ≤ cost len p / 4 + E

/-- With positive initial lengths, no nontrivial return can reach zero
during a continuous shortening satisfying the minimizing-walk estimate. -/
theorem positive_returns [Fintype V] {len : V → V → ℝ} {h : V → ℝ}
    {m : ℝ → V → V → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hp : ∀ v w, G.Adj v w → 0 < len v w)
    (ht : ∀ v w, G.Adj v w → len v w = |h w - h v|)
    (hi : m 0 = len)
    (hc : ∀ v w, G.Adj v w → Continuous fun t => m t v w)
    (hle : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ v w, G.Adj v w → m t v w ≤ len v w)
    (hb : LossControl G len h m T) :
    ∀ r : ShortReturn G, 0 < cost (signed h (m T)) r.walk := by
  classical
  apply first_contact (fun r : ShortReturn G => fun t => cost (signed h (m t)) r.walk)
    _ _ hT
  · intro t htime hnon r hz
    obtain ⟨E, loss⟩ := hb t htime
    have hlim := remove_error (signed h (m t)) len (m t) E hnon loss r.walk hz
    have hcost := signed_cost_lower ht (hle t htime) r.walk
    linarith [return_pos hp r]
  · intro r
    refine continuous_cost (fun t => signed h (m t)) ?_ r.walk
    intro v w e
    simp only [signed]
    by_cases hor : h v < h w
    · simp only [ite_eq_left hor]
      exact ((hc v w e).div_const _).neg
    · simp only [ite_eq_right hor]
      exact (continuous_const.mul (hc v w e)).div_const _
  · intro r
    rw [hi]
    have hcost := signed_cost_lower ht (m := len) (fun _ _ _ => le_rfl) r.walk
    linarith [return_pos hp r]

/-- With no negative return, minimum costs **to** a fixed vertex give
a potential. Prefixing a chosen path by one edge is an admissible competitor. -/
theorem min_potential [Fintype V] (gc : G.Connected) (c : V → V → ℝ)
    (h : ∀ r : ShortReturn G, 0 ≤ cost c r.walk) :
    ∃ P : V → ℝ, ∀ v w, G.Adj v w → P v ≤ c v w + P w := by
  obtain ⟨o⟩ := gc.nonempty
  choose path hpath using fun v => has_min gc c h v o
  exact ⟨fun v => cost c (path v), fun v w e => hpath v (.cons e (path w))⟩

/-- Equation (15) of the changing-lengths argument. At each time, the
estimate in `LossControl` need only be true when a minimizer exists.
Symmetry and positivity of the new lengths are used only at the final time.
The inequalities imply strict increase on the original uphill edges. -/
theorem signedPotential [Fintype V] (gc : G.Connected)
    {len : V → V → ℝ} {h : V → ℝ} {m : ℝ → V → V → ℝ} {T : ℝ}
    (hT : 0 ≤ T)
    (hp : ∀ v w, G.Adj v w → 0 < len v w)
    (ht : ∀ v w, G.Adj v w → len v w = |h w - h v|)
    (hi : m 0 = len)
    (hc : ∀ v w, G.Adj v w → Continuous fun t => m t v w)
    (hle : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ v w, G.Adj v w → m t v w ≤ len v w)
    (hs : ∀ v w, G.Adj v w → m T v w = m T w v)
    (hpos : ∀ v w, G.Adj v w → 0 < m T v w)
    (hb : LossControl G len h m T) :
    ∃ P : V → ℝ, ∀ v w, G.Adj v w → h v < h w →
      P v < P w ∧ m T v w / 1000 ≤ P w - P v ∧
        P w - P v ≤ 2001 * m T v w / 1000 := by
  have hreturns := positive_returns hT hp ht hi hc hle hb
  obtain ⟨P, hP⟩ := min_potential gc (signed h (m T)) fun r => (hreturns r).le
  refine ⟨P, ?_⟩
  intro v w e hor
  have hu := hP v w e
  have hd := hP w v e.symm
  rw [signed, ite_eq_left hor] at hu
  rw [signed, ite_eq_right (not_lt.mpr hor.le), ← hs v w e] at hd
  exact ⟨by linarith [hpos v w e], by linarith, by linarith⟩

#print axioms GNRS.Signed.reduce_cost
#print axioms GNRS.Signed.closed_nonneg
#print axioms GNRS.Signed.has_min
#print axioms GNRS.Signed.remove_error
#print axioms GNRS.Signed.signed_cost_lower
#print axioms GNRS.Signed.positive_returns
#print axioms GNRS.Signed.min_potential
#print axioms GNRS.Signed.signedPotential

end GNRS.Signed
