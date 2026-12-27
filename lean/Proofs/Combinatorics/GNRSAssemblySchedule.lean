import Proofs.Combinatorics.SeparatorBounds
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Find

/-!
# The reservation schedule of §8 of `Papers/gnrs-article.tex`

Along a branch, label each reservation by the time it was proposed. A finite
set of natural numbers then represents a list in chronological order. Rather
than storing predecessors, mark the first crossing for each threshold.
At most two times per ordered pair and the root are marked. When necessary
the youngest unmarked proposal can therefore be removed.

The schedule reads only the prefix ending at the current station. In the
retirement proof, the last time any *younger old* reservation disappears
determines a new launch adjacent to the old reservation. Only the number
of old reservations, never the number of later proposals, enters the loss.
-/

noncomputable section
namespace GNRS.Assembly.Schedule
open Finset Metric

/-- Maximum number of outstanding reservations after one station. -/
def capacity (k : ℕ) : ℕ := 2 * k ^ 2 + 2

/-- A root-to-leaf sequence of stations indexed from `0` through `n`.
Only the station sizes and monotonicity of distances to earlier stations
enter the combinatorics. Monotonicity follows whenever paths to earlier
stations must cross all intervening stations. -/
structure Route (V : Type*) [PseudoMetricSpace V] (k n : ℕ) where
  /-- Values after `n` are ignored. -/
  P : ℕ → Finset V
  nonempty : ∀ i ≤ n, (P i).Nonempty
  small : ∀ i ≤ n, (P i).card ≤ k
  nested : ∀ t ≤ n, ∀ p ∈ P t, ∀ i j, i ≤ j → j ≤ t →
    infDist p (P j) ≤ infDist p (P i)

namespace Route
variable {V : Type*} [PseudoMetricSpace V] {k n : ℕ} (R : Route V k n)

/-- Distance from a vertex to a station. -/
def d (x : V) (i : ℕ) := infDist x (R.P i)

/-- The earliest launch among those at distance at most `w` from
the first endpoint. Mark the permanent root if there is no such launch
or the two endpoints coincide. -/
def first (L : Finset ℕ) (w : ℝ) (p q : V) : ℕ := by
  classical
  exact if p = q then 0 else
    let F := L.filter fun i => R.d p i ≤ w
    if h : F.Nonempty then F.min' h else 0

/-- Each ordered pair in station `t` protects its first crossing for
each of the two thresholds. Mark the root as well in all cases. -/
def marked (K : ℝ) (t : ℕ) (L : Finset ℕ) : Finset ℕ :=
  let pairs := R.P t ×ˢ R.P t
  insert 0 ((pairs.image fun pq =>
    R.first L (4 * K * dist pq.1 pq.2) pq.1 pq.2) ∪
    (pairs.image fun pq => R.first L (dist pq.1 pq.2 / 20) pq.1 pq.2))

/-- Two marks per ordered pair suffice. Duplicate marks only decrease
the number unavailable for retirement. -/
theorem marked_card (K : ℝ) (t : ℕ) (ht : t ≤ n) (L : Finset ℕ) :
    (R.marked K t L).card < capacity k := by
  have h : (R.P t ×ˢ R.P t).card ≤ k ^ 2 := by
    rw [card_product, pow_two]
    exact Nat.mul_le_mul (R.small t ht) (R.small t ht)
  unfold marked capacity
  refine lt_of_le_of_lt (card_insert_le ..) ?_
  exact lt_of_le_of_lt (Nat.add_le_add_right ((card_union_le ..).trans
    (Nat.add_le_add (card_image_le.trans h) (card_image_le.trans h))) 1) (by omega)

/-- The list `L` here already contains the proposal. Keep all entries if
there is room and otherwise evict the largest unmarked time. -/
def keep (K : ℝ) (t : ℕ) (L : Finset ℕ) : Finset ℕ :=
  if capacity k < L.card then
    let U := L \ R.marked K t L
    if h : U.Nonempty then L.erase (U.max' h) else L
  else L

/-- On overflow the eviction exists, is unique and is the youngest
legal choice. The list is unchanged when there is no overflow. -/
theorem keep_spec (K : ℝ) (t : ℕ) (ht : t ≤ n) (L : Finset ℕ) :
    (L.card ≤ capacity k ∧ R.keep K t L = L) ∨
    (capacity k < L.card ∧ ∃ j ∈ L, j ∉ R.marked K t L ∧
      (∀ i ∈ L, i ∉ R.marked K t L → i ≤ j) ∧ R.keep K t L = L.erase j) := by
  by_cases h : capacity k < L.card
  · have ne := sdiff_nonempty_of_card_lt_card ((R.marked_card K t ht L).trans h)
    obtain ⟨inL,free⟩ := mem_sdiff.mp (max'_mem _ ne)
    exact Or.inr ⟨h, _, inL, free, fun i hi hn => le_max' _ _ (mem_sdiff.mpr ⟨hi,hn⟩),
      by simp [keep, h, ne]⟩
  · exact Or.inl ⟨le_of_not_gt h, by simp [keep, h]⟩

/-- Reservations present on arrival at station `t`, before proposing
the new launch. Since this uses only earlier stations, it can be copied
unchanged to every child at a branch. -/
def old (K : ℝ) : ℕ → Finset ℕ
  | 0 => ∅
  | t + 1 => R.keep K t (insert t (old K t))

/-- The list used for the tests at station `t`, including launches
that are retired immediately. -/
def live (K : ℝ) (t : ℕ) : Finset ℕ := insert t (R.old K t)

theorem old_card (K : ℝ) (t : ℕ) (ht : t ≤ n) :
    (R.old K t).card ≤ capacity k := by
  induction t with
  | zero => simp [old]
  | succ t ih =>
    have prev := ih (by omega)
    rw [old]
    rcases R.keep_spec K t (by omega) (insert t (R.old K t)) with h | ⟨_,j,hj,_,_,kept⟩
    · rw [h.2]
      exact h.1
    · rw [kept, card_erase_of_mem hj]
      have := card_insert_le t (R.old K t)
      omega

/-- The number of pairs needed while making a new proposal is at most
one above the permanent budget. -/
theorem live_card (K : ℝ) (t : ℕ) (ht : t ≤ n) :
    (R.live K t).card ≤ capacity k + 1 :=
  (card_insert_le ..).trans (Nat.add_le_add_right (R.old_card K t ht) 1)

/-- Every launch has a first removal time, counting all survivors at
the final singleton as retiring there. -/
private theorem terminates (K : ℝ) (i : ℕ) :
    ∃ t : ℕ, i ≤ t ∧ (n ≤ t ∨ i ∉ R.old K (t+1)) :=
  ⟨max i n, le_max_left .., Or.inl (le_max_right ..)⟩

/-- Last station at which the launch `i` is still tested. -/
def retire (K : ℝ) (i : ℕ) : ℕ := Nat.find (R.terminates K i)

theorem launch_le (K : ℝ) (i : ℕ) : i ≤ R.retire K i :=
  (Nat.find_spec (R.terminates K i)).1

theorem retire_le (K : ℝ) {i : ℕ} (hi : i ≤ n) : R.retire K i ≤ n :=
  Nat.find_min' (R.terminates K i) ⟨hi, Or.inl le_rfl⟩

/-- No later insertion can revive a retired launch. -/
theorem mem_old {K : ℝ} {i t : ℕ} (ht : t ≤ n) :
    i ∈ R.old K t ↔ i < t ∧ t ≤ R.retire K i := by
  constructor
  · intro hi
    induction t with
    | zero => simp [old] at hi
    | succ t ih =>
      have mem : i ∈ insert t (R.old K t) := by
        rw [old] at hi
        rcases R.keep_spec K t (by omega) (insert t (R.old K t)) with h | ⟨_,j,_,_,_,kept⟩
        · rwa [h.2] at hi
        · rw [kept] at hi
          exact mem_of_mem_erase hi
      have le : i ≤ t ∧ t ≤ R.retire K i := by
        rcases mem_insert.mp mem with eq | h
        · subst t
          exact ⟨le_rfl,R.launch_le K i⟩
        · obtain ⟨a,b⟩ := ih (by omega) h
          exact ⟨a.le,b⟩
      refine ⟨Nat.lt_succ_of_le le.1, ?_⟩
      rcases le.2.eq_or_lt with ht' | gt
      · have ex := (Nat.find_spec (R.terminates K i)).2
        change n ≤ R.retire K i ∨ i ∉ R.old K (R.retire K i + 1) at ex
        rw [← ht'] at ex
        exact (ex.resolve_left (by omega) hi).elim
      · exact gt
  · rintro ⟨hi,hr⟩
    cases t with
    | zero => omega
    | succ t =>
      by_contra h
      exact Nat.find_min (R.terminates K i) hr ⟨by omega, Or.inr h⟩

theorem mem_live {K : ℝ} {i t : ℕ} (ht : t ≤ n) :
    i ∈ R.live K t ↔ i ≤ t ∧ t ≤ R.retire K i := by
  rw [live, mem_insert, R.mem_old ht]
  have := R.launch_le K i
  omega

/-- Before the terminal singleton every removal is a single unmarked
launch. This includes the case when the current launch is rejected. -/
private theorem evict {K : ℝ} {i t : ℕ} (ht : t < n) (hr : R.retire K i = t) :
    i ∉ R.marked K t (R.live K t) ∧ R.old K (t+1) = (R.live K t).erase i := by
  have here : i ∈ R.live K t :=
    (R.mem_live ht.le).mpr ⟨(R.launch_le K i).trans hr.le, hr.ge⟩
  have gone : i ∉ R.old K (t+1) := by
    rw [R.mem_old ht, hr]
    omega
  change i ∉ R.keep K t (R.live K t) at gone
  rcases R.keep_spec K t ht.le (R.live K t) with h | ⟨_,j,_,free,_,kept⟩
  · exact (gone (h.2.symm ▸ here)).elim
  · rw [kept] at gone
    have eq : i = j := by_contra fun ne => gone (mem_erase.mpr ⟨ne,here⟩)
    subst j
    exact ⟨free,kept⟩

theorem retire_root (K : ℝ) : R.retire K 0 = n := by
  apply le_antisymm (R.retire_le K (Nat.zero_le n))
  by_contra! early
  exact (R.evict early rfl).1 (mem_insert_self ..)

/-- Distinct reservations can retire together only at the leaf. -/
theorem retire_unique {K : ℝ} {i j : ℕ} (hi : R.retire K i < n)
    (hs : R.retire K j = R.retire K i) : j = i := by
  by_contra ne
  have here : j ∈ R.live K (R.retire K i) :=
    (R.mem_live hi.le).mpr ⟨(R.launch_le K j).trans hs.le,hs.ge⟩
  have survived : j ∈ R.old K (R.retire K i + 1) := by
    rw [(R.evict hi rfl).2]
    exact mem_erase.mpr ⟨ne,here⟩
  have := (R.mem_old hi).mp survived
  omega

/-- If `i,j` are consecutive and the threshold lies between their
distances, then the selected first crossing is exactly `j`. -/
private theorem first_eq {K : ℝ} {i j t : ℕ} (ht : t ≤ n) (hi : i < j)
    (hj : j ∈ R.live K t) (gap : ∀ a ∈ R.live K t, i < a → a < j → False)
    {p q : V} (hp : p ∈ R.P t) (hne : p ≠ q) {w : ℝ}
    (below : R.d p j ≤ w) (above : w < R.d p i) :
    R.first (R.live K t) w p q = j := by
  classical
  let F := (R.live K t).filter fun a => R.d p a ≤ w
  have mem : j ∈ F := mem_filter.mpr ⟨hj,below⟩
  have ne : F.Nonempty := ⟨j,mem⟩
  have eq : F.min' ne = j := by
    refine le_antisymm (min'_le _ _ mem) ?_
    obtain ⟨liveA,small⟩ := mem_filter.mp (F.min'_mem ne)
    by_contra! earlier
    have bound := ((R.mem_live ht).mp hj).1
    have pre : F.min' ne ≤ i := le_of_not_gt fun lt => gap _ liveA lt earlier
    exact above.not_ge ((R.nested t ht p hp _ i pre (by omega)).trans small)
  unfold first
  rw [ite_eq_right hne]
  exact (dite_eq_left ne).trans eq

/-- An actual pre-leaf eviction misses both protection thresholds for
every pair in its station. This uses `≤` at the younger launch. -/
theorem missed {K : ℝ} {i j t : ℕ} (ht : t < n) (hr : R.retire K j = t)
    (hi : i < j) (gap : ∀ a ∈ R.live K t, i < a → a < j → False)
    {p q : V} (hp : p ∈ R.P t) (hq : q ∈ R.P t) (hne : p ≠ q) :
    ¬ Protected K (R.d p j) (R.d p i) (dist p q) := by
  have hj : j ∈ R.live K t :=
    (R.mem_live ht.le).mpr ⟨(R.launch_le K j).trans hr.le,hr.ge⟩
  have pair : (p,q) ∈ R.P t ×ˢ R.P t := mem_product.mpr ⟨hp,hq⟩
  intro protectedPair
  apply (R.evict ht hr).1
  apply mem_insert_of_mem
  apply mem_union.mpr
  rcases protectedPair with h | h
  · exact Or.inl (mem_image.mpr ⟨(p,q),pair,R.first_eq ht.le hi hj gap hp hne h.1 h.2⟩)
  · exact Or.inr (mem_image.mpr ⟨(p,q),pair,R.first_eq ht.le hi hj gap hp hne h.1 h.2⟩)

/-- Old reservations younger than `i` when we arrive at separator `s`.
Only these can intervene between `i` and a launch made at or below `s`. -/
def younger (K : ℝ) (s i : ℕ) := (R.old K s).filter (i < ·)

/-- Last retirement time among the younger entries, defaulting to the
separator time itself. Its distance is the capped minimum in Lemma 8.2. -/
private theorem last_time (K : ℝ) {s : ℕ} (hs : s ≤ n) (i : ℕ) :
    ∃ T, s ≤ T ∧ T ≤ n ∧ (T = s ∨ ∃ a ∈ R.younger K s i, R.retire K a = T) ∧
      ∀ a ∈ R.younger K s i, R.retire K a ≤ T := by
  let ts := insert s ((R.younger K s i).image (R.retire K))
  have hs' : s ∈ ts := mem_insert_self ..
  have ne : ts.Nonempty := ⟨s,hs'⟩
  have atEnd := mem_insert.mp (ts.max'_mem ne)
  refine ⟨ts.max' ne,le_max' _ _ hs',?_,atEnd.imp_right mem_image.mp,
    fun a ha => le_max' _ _ (mem_insert_of_mem (mem_image_of_mem _ ha))⟩
  rcases atEnd with eq | later
  · exact eq.le.trans hs
  · obtain ⟨a,ha,eq⟩ := mem_image.mp later
    have lt := ((R.mem_old hs).mp (mem_filter.mp ha).1).1
    exact eq.ge.trans (R.retire_le K (lt.le.trans hs))

/-- Select the earliest post-separator launch still tested at `T`.
There is always one, since the proposal at `T` itself is tested.
When it retires strictly before the leaf, any intervening old entry
would have to retire at exactly that step too, which is impossible. -/
private theorem successor {K : ℝ} {s i T : ℕ} (hs : s ≤ T) (ht : T ≤ n)
    (last : ∀ a ∈ R.younger K s i, R.retire K a ≤ T) :
    ∃ j, s ≤ j ∧ j ≤ T ∧ T ≤ R.retire K j ∧
      (R.retire K j < n →
        ∀ a ∈ R.live K (R.retire K j), i < a → a < j → False) := by
  let f (j : ℕ) := s ≤ j ∧ T ≤ R.retire K j
  have ex : ∃ j, f j := ⟨T,hs,R.launch_le K T⟩
  let j := Nat.find ex
  obtain ⟨sj,tj⟩ := Nat.find_spec ex
  refine ⟨j,sj,Nat.find_min' ex ⟨hs,R.launch_le K T⟩,tj,?_⟩
  intro early a ha lo high
  have later := ((R.mem_live early.le).mp ha).2
  by_cases after : s ≤ a
  · exact Nat.find_min ex high ⟨after,tj.trans later⟩
  · have young : a ∈ R.younger K s i := mem_filter.mpr
      ⟨(R.mem_old (hs.trans ht)).mpr ⟨by omega,hs.trans (tj.trans later)⟩,lo⟩
    exact high.ne (R.retire_unique early (le_antisymm ((last a young).trans tj) later))

/-- The two hypotheses of `lem:retire` for an endpoint `x`, a parent-side
point `y`, and a separating station `s`. The disagreement distance `E` is
already averaged over all preparations. No event is required to hold
simultaneously along a path. -/
structure Tests (x y : V) (s : ℕ) (E : V → V → ℝ) (U b K G : ℝ) : Prop where
  /-- Upper control and triangle inequality of the disagreement cost. -/
  upper : ∀ p q, E p q ≤ U * dist p q
  triangle : ∀ p q r, E p r ≤ E p q + E q r
  nonneg : 0 ≤ E y x
  unit : 1 ≤ U
  launch_pos : 0 < b
  parameter : K = 1 + (1 + U) / b
  gap_unit : 1 ≤ G
  /-- Lower bound through the retirement of every new launch. -/
  launch : ∀ j, s ≤ j → ∀ t, j ≤ t → t ≤ R.retire K j → t ≤ n →
    ∀ p ∈ R.P t, b * R.d p j ≤ E y p
  /-- The gap test can also use an older launch, provided it is still
  present at the test station. -/
  gap : ∀ i t, s ≤ t → t ≤ n → i ∈ R.live K t → 0 < R.d x t →
    (R.d x i ≤ 200 * K * R.d x t ∨
      ∃ p ∈ R.P t, R.d x t = dist x p ∧
        ∀ q ∈ R.P t, dist p q < R.d x t / 4 ∨ 10 * R.d x i < dist p q) →
    R.d x t ≤ G * max (E y x) (R.d x (R.retire K i))

variable {R} {x y : V} {s : ℕ} {E : V → V → ℝ} {U b K G : ℝ}
/-- Changing the future path leaves each earlier crossing unchanged. -/
private theorem first_congr {m : ℕ} {Q : Route V k m} {L : Finset ℕ}
    (same : ∀ i ∈ L, R.P i = Q.P i) (w : ℝ) (p q : V) :
    R.first L w p q = Q.first L w p q := by
  have eq : (L.filter fun i => R.d p i ≤ w) = L.filter fun i => Q.d p i ≤ w := by
    apply filter_congr
    intro i hi
    rw [d,d,same i hi]
  unfold first
  rw [eq]

/-- Branch consistency. Any two paths with the same stations strictly
before `s` arrive with the same old list, even if they have different
lengths. In particular, no future endpoint enters the choices. -/
theorem old_congr {m : ℕ} {Q : Route V k m} (K : ℝ)
    (hs : s ≤ n) (same : ∀ i < s, R.P i = Q.P i) :
    R.old K s = Q.old K s := by
  induction s with
  | zero => rfl
  | succ t ih =>
    have prev := ih (by omega) (fun i hi => same i (by omega))
    have agree : ∀ i ∈ R.live K t, R.P i = Q.P i := by
      intro i hi
      exact same i (Nat.lt_succ_of_le ((R.mem_live (by omega)).mp hi).1)
    have marks : R.marked K t (R.live K t) = Q.marked K t (R.live K t) := by
      unfold marked
      simp only [same t (by omega),first_congr agree]
    rw [old,old,← prev]
    change R.keep K t (R.live K t) = Q.keep K t (R.live K t)
    unfold keep
    rw [marks]


namespace Tests
variable (H : R.Tests x y s E U b K G)

include H

private theorem one_le : 1 ≤ K := by
  rw [H.parameter]
  exact le_add_of_nonneg_right (div_nonneg (add_nonneg zero_le_one
    (zero_le_one.trans H.unit)) H.launch_pos.le)

/-- At a nearest point of a retirement station the launch estimate and
the global upper bound give both the factor `K` and the sharper
factor `K - 1` needed before adding the displacement of the point. -/
private theorem launch_cost {j : ℕ} (sj : s ≤ j) (jn : j ≤ n) {p : V}
    (hp : p ∈ R.P (R.retire K j)) :
    R.d p j ≤ (K - 1) * max (E y x) (dist x p) := by
  have bnd := (H.launch j sj _ (R.launch_le K j) le_rfl
    (R.retire_le K jn) p hp).trans ((H.triangle y x p).trans
      (add_le_add le_rfl (H.upper x p)))
  rw [H.parameter, add_sub_cancel_left, div_mul_eq_mul_div, le_div_iff₀ H.launch_pos,
    mul_comm (R.d p j), add_mul, one_mul]
  exact bnd.trans (add_le_add (le_max_left ..) (mul_le_mul_of_nonneg_left
    (le_max_right ..) (zero_le_one.trans H.unit)))

/-- Supply the numerical retirement hypotheses from the actual history.
If the first gap test fails, look at the successor's retirement station.
Either the second test applies there, or an intermediate distance in that
station witnesses the two missed thresholds in `GNRS.Retirement`. -/
private theorem step (hx : x ∈ R.P n) {i T : ℕ}
    (hs : s ≤ T) (ht : T ≤ n) (hi : i ∈ R.old K s)
    (last : ∀ a ∈ R.younger K s i, R.retire K a ≤ T) :
    Retirement K G (E y x) (R.d x s) (R.d x (R.retire K i)) (R.d x T) := by
  have dec : ∀ i j, i ≤ j → j ≤ n → R.d x j ≤ R.d x i := R.nested n le_rfl x hx
  have sn := hs.trans ht
  obtain ⟨is,si⟩ := (R.mem_old sn).mp hi
  have oldLive := (R.mem_live sn).mpr ⟨is.le,si⟩
  have ir := R.retire_le K (is.le.trans sn)
  intro lower
  have positive : 0 < R.d x s :=
    (lt_of_le_of_lt infDist_nonneg lower).trans_le (dec s T hs ht)
  refine ⟨R.d x i,fun near => H.gap i s le_rfl sn oldLive positive (Or.inl near),?_⟩
  intro _
  obtain ⟨j,sj,jt,tj,adj⟩ := R.successor hs ht last
  have jn := jt.trans ht
  let u := R.retire K j
  have un : u ≤ n := R.retire_le K jn
  have su := hs.trans tj
  obtain ⟨p,hp,prox⟩ := (R.P u).finite_toSet.isCompact.exists_infDist_eq_dist
    (coe_nonempty.mpr (R.nonempty u un)) x
  change R.d x u = dist x p at prox
  have start := H.launch_cost sj jn hp
  rw [← prox] at start
  have move : R.d x j ≤ R.d p j + R.d x u := by
    rw [prox]
    exact infDist_le_infDist_add_dist
  refine ⟨R.d x u,?_,?_⟩
  · linarith only [dec j T jt ht,move,start,le_max_right (E y x) (R.d x u)]
  intro ahead costs
  have before : u < R.retire K i := lt_of_not_ge fun h =>
    ahead.not_ge (dec _ _ h un)
  have early := before.trans_le ir
  have liveI := (R.mem_live un).mpr ⟨is.le.trans su,before.le⟩
  have pos := H.nonneg.trans_lt costs
  by_cases clear : ∀ q ∈ R.P u, dist p q < R.d x u / 4 ∨ 10 * R.d x i < dist p q
  · exact Or.inl (H.gap i u su un liveI pos (Or.inr ⟨p,hp,prox,clear⟩))
  push Not at clear
  obtain ⟨q,hq,lo,high⟩ := clear
  have ne : p ≠ q := by
    rintro rfl
    rw [dist_self] at lo
    linarith only [pos,lo]
  refine Or.inr ⟨R.d p j,R.d p i,dist p q,?_,?_,?_,lo,high,
    R.missed early rfl (is.trans_le sj) (adj early) hp hq ne⟩
  · rw [max_eq_right costs.le] at start
    linarith only [pos,start]
  · have back : R.d p j ≤ R.d x j + dist p x := infDist_le_infDist_add_dist
    rw [dist_comm p x, ← prox] at back
    linarith only [back,dec s j sj jn,dec s u su un]
  · have forward : R.d x i ≤ R.d p i + dist x p := infDist_le_infDist_add_dist
    rw [← prox] at forward
    linarith only [forward,dec s u su un]

/-- Induct on a strict bound for the number of younger old entries.
If the capped minimum comes from a later launch, that launch has a
strictly smaller younger set. Thus only the old list consumes factors. -/
private theorem chain (hx : x ∈ R.P n) (hs : s ≤ n) (B : ℕ) :
    ∀ i ∈ R.old K s, (R.younger K s i).card < B →
      R.d x s ≤ (K * G) ^ B * max (E y x) (R.d x (R.retire K i)) := by
  have unit := one_le_mul_of_one_le_of_one_le H.one_le H.gap_unit
  induction B with
  | zero => intro i hi count; omega
  | succ B ih =>
    intro i hi count
    obtain ⟨T,st,tn,whenT,last⟩ := R.last_time K hs i
    have localBound := retirement_bound H.one_le H.gap_unit H.nonneg
      (show 0 ≤ R.d x s from infDist_nonneg) (R.nested n le_rfl x hx s T st tn)
      (H.step hx st tn hi last)
    have prev : R.d x s ≤ (K * G) ^ B * max (E y x) (R.d x T) := by
      rcases whenT with rfl | ⟨a,ha,eq⟩
      · exact (le_max_right ..).trans (le_mul_of_one_le_left
          (le_max_of_le_left H.nonneg) (one_le_pow₀ unit))
      · have below : R.younger K s a ⊂ R.younger K s i := by
          refine ⟨?_,fun bad => lt_irrefl a (mem_filter.mp (bad ha)).2⟩
          intro j hj
          exact mem_filter.mpr ⟨(mem_filter.mp hj).1,
            (mem_filter.mp ha).2.trans (mem_filter.mp hj).2⟩
        rw [← eq]
        exact ih a (mem_filter.mp ha).1 ((card_lt_card below).trans_le
          (Nat.le_of_lt_succ count))
    rw [pow_succ, mul_assoc]
    apply prev.trans
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg (zero_le_one.trans unit) _)
    exact max_le ((le_max_left ..).trans
      (le_mul_of_one_le_left (le_max_of_le_left H.nonneg) unit)) localBound

/-- Lemma `lem:retire` of the revised article, including the root case
and immediate retirement. The loss depends only on the station size
bound and the two estimates. The terminal station need only contain
`x` for this implication. -/
theorem retirement (hx : x ∈ R.P n) (hs : s ≤ n) :
    R.d x s ≤ (K * G) ^ capacity k * E y x := by
  have root : R.d x (R.retire K 0) = 0 := by
    rw [R.retire_root]
    exact infDist_zero_of_mem hx
  rcases Nat.eq_zero_or_pos s with eq | pos
  · subst s
    rcases (show 0 ≤ R.d x 0 from infDist_nonneg).eq_or_lt with eq | pos
    · rw [← eq]
      exact mul_nonneg (pow_nonneg (mul_nonneg (zero_le_one.trans H.one_le)
        (zero_le_one.trans H.gap_unit)) _) H.nonneg
    have test := H.gap 0 0 le_rfl hs (mem_insert_self ..) pos
      (Or.inl (le_mul_of_one_le_left pos.le (one_le_mul_of_one_le_of_one_le
        (by norm_num) H.one_le)))
    rw [root,max_eq_left H.nonneg] at test
    refine test.trans (mul_le_mul_of_nonneg_right ?_ H.nonneg)
    have unit := one_le_mul_of_one_le_of_one_le H.one_le H.gap_unit
    calc
      G ≤ K * G := le_mul_of_one_le_left (zero_le_one.trans H.gap_unit) H.one_le
      _ = (K * G) ^ 1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ unit (by unfold capacity; omega)
  · have here : 0 ∈ R.old K s := (R.mem_old hs).mpr ⟨pos,hs.trans (R.retire_root K).ge⟩
    have strict : R.younger K s 0 ⊂ R.old K s := by
      refine ⟨filter_subset ..,fun bad => lt_irrefl 0 (mem_filter.mp (bad here)).2⟩
    have h := H.chain hx hs (capacity k) 0 here
      ((card_lt_card strict).trans_le (R.old_card K s hs))
    rwa [root,max_eq_left H.nonneg] at h

end Tests

#print axioms marked_card
#print axioms keep_spec
#print axioms old_card
#print axioms live_card
#print axioms launch_le
#print axioms retire_le
#print axioms mem_old
#print axioms mem_live
#print axioms retire_root
#print axioms retire_unique
#print axioms missed
#print axioms old_congr
#print axioms Tests.retirement
end Route
end GNRS.Assembly.Schedule
