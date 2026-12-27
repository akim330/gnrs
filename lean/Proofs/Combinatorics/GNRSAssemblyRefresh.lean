import Proofs.Combinatorics.GNRSRealMarginal
import Proofs.Combinatorics.CliqueAssembly
import Mathlib.Algebra.BigOperators.Field

/-!
# Frozen thresholds on a branch of an assembly

This is the finite version of `lem:refresh` in §8 of
`Papers/gnrs-article.tex`. Condition on the preparation and on the signed
index. The atoms are the left endpoints of intervals between levels and
carry their lengths. Every redraw is uniform in *length*, including when
the same level occurs at several vertices. The estimate has no dependence
on the length of the list of stations.
-/

noncomputable section
namespace GNRS.Assembly.Refresh
open Finset

section Draw

variable {I J K : Type*} [DecidableEq K]

/-- Weight of a single pattern under a finite table of observations. -/
def mass (S : Finset I) (w : I → ℝ) (tag : I → K) (c : K) : ℝ :=
  ∑ i ∈ S with tag i = c, w i

/-- Draw from the new table conditional on the incoming pattern.
Only patterns of positive mass are requested by a positive row. -/
def draw (S : Finset I) (w : I → ℝ) (tag : I → K) (c : K) (i : I) : ℝ :=
  if tag i = c then w i / mass S w tag c else 0

variable {S : Finset I} {w : I → ℝ} {tag : I → K} {c : K}

lemma mass_pos (hw : ∀ i ∈ S, 0 < w i) {i : I} (hi : i ∈ S) :
    0 < mass S w tag (tag i) :=
  sum_pos (fun j hj => hw j (mem_filter.mp hj).1)
    ⟨i, mem_filter.mpr ⟨hi, rfl⟩⟩

lemma draw_nonneg (hw : ∀ i ∈ S, 0 < w i) {i : I} (hi : i ∈ S) :
    0 ≤ draw S w tag c i := by
  unfold draw
  split
  · subst c
    exact div_nonneg (hw i hi).le (mass_pos hw hi).le
  · exact le_rfl

/-- Both redraw steps preserve every station bit, including ties. -/
lemma draw_support {i : I} (h : draw S w tag c i ≠ 0) : tag i = c := by
  by_contra hn
  exact h (ite_eq_right hn)

/-- Row sums are one on every pattern of positive weight. -/
lemma draw_sum (h : 0 < mass S w tag c) :
    ∑ i ∈ S, draw S w tag c i = 1 := by
  unfold draw
  rw [← sum_filter, ← sum_div]
  exact div_self h.ne'

/-- A conditional redraw transports the incoming weights exactly when
the two pattern traces agree. No shared labeling of rows is needed. -/
theorem transport {T : Finset J} {u : J → ℝ} {src : J → K}
    (hw : ∀ i ∈ S, 0 < w i)
    (ht : ∀ c, mass T u src c = mass S w tag c) {i : I} (hi : i ∈ S) :
    ∑ j ∈ T, u j * draw S w tag (src j) i = w i := by
  -- Group incoming rows with the pattern of this particular outgoing row.
  calc
    _ = ∑ j ∈ T, if src j = tag i then u j * (w i / mass S w tag (tag i)) else 0 := by
      refine sum_congr rfl fun j _ => ?_
      by_cases he : src j = tag i
      · simp [draw, he]
      · simp [draw, he, Ne.symm he]
    _ = mass T u src (tag i) * (w i / mass S w tag (tag i)) := by
      rw [← sum_filter, ← sum_mul]; rfl
    _ = w i := by
      rw [ht, mul_div_cancel₀ _ (mass_pos hw hi).ne']

end Draw

/-- Finite quadrature for the relevant levels in `[-M,M]`. Zero-length
intervals can be discarded. The empty grid is allowed for `M = 0`. -/
structure Grid where
  /-- The two cutoff levels are `-M` and `M`. -/
  M : ℝ
  /-- Left endpoints of cells of positive length. -/
  atoms : Finset ℝ
  /-- Atom lengths. -/
  w : ℝ → ℝ
  /-- The top cutoff is excluded, as required by strict threshold bits. -/
  bounded : ∀ t ∈ atoms, t ∈ Set.Ico (-M) M
  /-- Positive weights keep every occupied pattern denominator positive. -/
  pos : ∀ t ∈ atoms, 0 < w t
  /-- Total unnormalized length. -/
  total : ∑ t ∈ atoms, w t = M + M

/-- The sweep convention in the paper. -/
def bit (v t : ℝ) : ℝ := if t < v then 1 else 0

namespace Grid

variable (g : Grid)

/-- The exact cumulative mass at a specified level. -/
def Realizes (v : ℝ) : Prop := ∑ t ∈ g.atoms, g.w t * bit v t = g.M + v

lemma realizes_low : g.Realizes (-g.M) := by
  unfold Realizes
  rw [add_neg_cancel]
  exact sum_eq_zero fun t ht => by simp [bit, (g.bounded t ht).1.not_gt]

lemma realizes_high : g.Realizes g.M := by
  unfold Realizes
  refine Eq.trans ?_ g.total
  exact sum_congr rfl fun t ht => by simp [bit, (g.bounded t ht).2]

/-- Choose one grid before any redraws. A single finite set can include
the levels for every index, sign, station and piece of a preparation. -/
theorem exists_grid (S : Finset ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hS : ∀ v ∈ S, v ∈ Set.Icc (-M) M) :
    ∃ g : Grid, g.M = M ∧ ∀ v ∈ S, g.Realizes v := by
  obtain ⟨Ω, m, hm, htot, hgrid⟩ :=
    Shifts.finite_grid (S.image (· + M)) (add_nonneg hM hM) (by
      intro u hu
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hu
      exact ⟨by linarith [(hS v hv).1], add_le_add_left (hS v hv).2 M⟩)
  -- Remove zero weights before translating the support to the left.
  let A := Ω.filter (fun t => 0 < m t)
  have discardZeros (f : ℝ → ℝ) :
      ∑ t ∈ A, m t * f t = ∑ t ∈ Ω, m t * f t := by
    refine sum_subset (filter_subset _ _) fun t ht hn => ?_
    have hz : m t = 0 := ((hm t ht).2.eq_or_lt.resolve_right
      (fun hp => hn (mem_filter.mpr ⟨ht, hp⟩))).symm
    rw [hz, zero_mul]
  have inj : Set.InjOn (fun t => t - M) ↑A := fun _ _ _ _ h => sub_left_inj.mp h
  refine ⟨⟨M, A.image (· - M), fun t => m (t + M), ?_, ?_, ?_⟩, rfl, ?_⟩
  · intro t ht
    obtain ⟨u, hu, rfl⟩ := mem_image.mp ht
    obtain ⟨h₁, h₂⟩ := (hm u (mem_filter.mp hu).1).1
    exact ⟨by linarith, by linarith⟩
  · intro t ht
    obtain ⟨u, hu, rfl⟩ := mem_image.mp ht
    simpa using (mem_filter.mp hu).2
  · rw [sum_image inj]
    simpa using (discardZeros (fun _ => 1)).trans (by simpa using htot : (∑ t ∈ Ω, m t * 1) = M + M)
  · intro v hv
    simp only [Realizes, sum_image inj, sub_add_cancel, bit, sub_lt_iff_lt_add]
    rw [discardZeros, add_comm M v]
    simpa [sum_filter, mul_ite] using hgrid _ (mem_image_of_mem (fun x => x + M) hv)

end Grid

/-- A station only observes the levels above the sampled threshold.
Identical patterns form an interval, closed at its lower endpoint. -/
def pattern (P : Finset ℝ) (t : ℝ) : Finset ℝ := P.filter (t < ·)

private lemma separates {P : Finset ℝ} {t u : ℝ} (hle : t ≤ u)
    (hne : pattern P t ≠ pattern P u) : ∃ b ∈ P, t < b ∧ b ≤ u := by
  by_contra hn
  apply hne
  ext b
  simp only [pattern, mem_filter]
  exact ⟨fun h => ⟨h.1, lt_of_not_ge fun hb => hn ⟨b, h.1, h.2, hb⟩⟩,
    fun h => ⟨h.1, hle.trans_lt h.2⟩⟩

namespace Grid

variable (g : Grid)

/-- Backwards expectation for a station redraw. -/
def average (P : Finset ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ u ∈ g.atoms, draw g.atoms g.w (pattern P) (pattern P t) u * f u

lemma average_congr {P : Finset ℝ} {t u : ℝ} (h : pattern P t = pattern P u)
    (f : ℝ → ℝ) : g.average P f t = g.average P f u := by
  unfold average
  rw [h]

/-- The threshold integral is invariant under one step. -/
theorem average_sum (P : Finset ℝ) (f : ℝ → ℝ) :
    ∑ t ∈ g.atoms, g.w t * g.average P f t = ∑ t ∈ g.atoms, g.w t * f t := by
  simp only [average, mul_sum, ← mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun t ht => ?_
  rw [← sum_mul, transport g.pos (fun _ => rfl) ht]

/-- A pointwise upper bound on one interval is also an upper bound on
its conditional average. -/
lemma average_le {P : Finset ℝ} {f : ℝ → ℝ} {t a : ℝ} (ht : t ∈ g.atoms)
    (h : ∀ u ∈ g.atoms, pattern P u = pattern P t → f u ≤ a) :
    g.average P f t ≤ a := by
  have hone := draw_sum (tag := pattern P) (mass_pos g.pos ht)
  calc
    _ ≤ ∑ u ∈ g.atoms, draw g.atoms g.w (pattern P) (pattern P t) u * a := by
      refine sum_le_sum fun u hu => ?_
      by_cases he : pattern P u = pattern P t
      · exact mul_le_mul_of_nonneg_left (h u hu he) (draw_nonneg g.pos hu)
      · simp [draw, he]
    _ = a := by rw [← sum_mul, hone, one_mul]

lemma le_average {P : Finset ℝ} {f : ℝ → ℝ} {t a : ℝ} (ht : t ∈ g.atoms)
    (h : ∀ u ∈ g.atoms, pattern P u = pattern P t → a ≤ f u) :
    a ≤ g.average P f t := by
  have hone := draw_sum (tag := pattern P) (mass_pos g.pos ht)
  calc
    _ = ∑ u ∈ g.atoms, draw g.atoms g.w (pattern P) (pattern P t) u * a := by
      rw [← sum_mul, hone, one_mul]
    _ ≤ _ := by
      refine sum_le_sum fun u hu => ?_
      by_cases he : pattern P u = pattern P t
      · exact mul_le_mul_of_nonneg_left (h u hu he) (draw_nonneg g.pos hu)
      · simp [draw, he]

/-- Ordered, disjoint intervals cannot reverse the order of averages.
No assumption of equal atom lengths is made. -/
theorem average_antitone (P : Finset ℝ) {f : ℝ → ℝ} (hf : AntitoneOn f ↑g.atoms) :
    AntitoneOn (g.average P f) ↑g.atoms := by
  intro t ht u hu htu
  by_cases he : pattern P t = pattern P u
  · exact (g.average_congr he f).ge
  obtain ⟨b, hb, htb, hbu⟩ := separates htu he
  refine g.average_le hu fun v hv hvu => g.le_average ht fun s hs hst => hf hs hv ?_
  -- The breakpoint b puts all of t's interval strictly before u's.
  have hbs : b ∈ pattern P s := hst.symm ▸ mem_filter.mpr ⟨hb, htb⟩
  have hbv : b ∉ pattern P v := by
    rw [hvu]
    exact fun h => hbu.not_gt (mem_filter.mp h).2
  exact (mem_filter.mp hbs).2.le.trans (le_of_not_gt fun h => hbv (mem_filter.mpr ⟨hb,h⟩))

/-- For a list of stations in chronological order, integrate the final
bit starting at the last station and ending at the first. -/
def backwards (L : List (Finset ℝ)) (v : ℝ) : ℝ → ℝ :=
  L.foldr g.average (bit v)

theorem backwards_sum (L : List (Finset ℝ)) {v : ℝ} (hv : g.Realizes v) :
    ∑ t ∈ g.atoms, g.w t * g.backwards L v t = g.M + v := by
  induction L with
  | nil => exact hv
  | cons P L ih => exact (g.average_sum P (g.backwards L v)).trans ih

theorem backwards_antitone (L : List (Finset ℝ)) (v : ℝ) :
    AntitoneOn (g.backwards L v) ↑g.atoms := by
  induction L with
  | nil =>
    intro t _ u _ htu
    change bit v u ≤ bit v t
    by_cases h : u < v
    · simp [bit, h, htu.trans_lt h]
    · simp only [bit, ite_eq_right h]
      split <;> simp
  | cons P L ih => exact g.average_antitone P ih

theorem backwards_mem (L : List (Finset ℝ)) (v : ℝ) {t : ℝ} (ht : t ∈ g.atoms) :
    g.backwards L v t ∈ Set.Icc (0 : ℝ) 1 := by
  induction L generalizing t with
  | nil =>
    change bit v t ∈ _
    unfold bit
    split <;> simp
  | cons P L ih =>
    exact ⟨g.le_average (P := P) (f := g.backwards L v) ht fun _ hu _ => (ih hu).1,
      g.average_le (P := P) (f := g.backwards L v) ht fun _ hu _ => (ih hu).2⟩

/-- The optimal deterministic prediction has a breakpoint at a station
level, with ties resolved in favor of one. The two cutoff levels account
for the all-zero and all-one predictions. -/
theorem prediction (P : Finset ℝ) (L : List (Finset ℝ)) (v : ℝ) :
    ∃ b ∈ insert (-g.M) (insert g.M P), ∀ t ∈ g.atoms,
      t < b ↔ 1 - g.backwards (P :: L) v t ≤ g.backwards (P :: L) v t := by
  let q := g.backwards (P :: L) v
  let A := g.atoms.filter (fun t => 1 - q t ≤ q t)
  let B := g.atoms.filter (fun t => q t < 1 - q t)
  by_cases ha : A.Nonempty
  · by_cases hb : B.Nonempty
    · -- At the last accepted and first rejected atoms the patterns
      -- differ, because the first redraw erases all other information.
      obtain ⟨x, hx, hxmax⟩ := A.exists_max_image id ha
      obtain ⟨y, hy, hymin⟩ := B.exists_min_image id hb
      obtain ⟨hxΩ, hxa⟩ := mem_filter.mp hx
      obtain ⟨hyΩ, hyb⟩ := mem_filter.mp hy
      have hxy : q y < q x := by linarith
      have hlt : x < y := lt_of_not_ge fun h =>
        hxy.not_ge (g.backwards_antitone (P :: L) v hyΩ hxΩ h)
      have hne : pattern P x ≠ pattern P y := fun h =>
        hxy.ne' (g.average_congr h (g.backwards L v))
      obtain ⟨b, hbP, hxb, hby⟩ := separates hlt.le hne
      refine ⟨b, mem_insert_of_mem (mem_insert_of_mem hbP), fun t ht => ⟨?_, ?_⟩⟩
      · intro h
        exact le_of_not_gt fun hn =>
          h.not_ge (hby.trans (hymin t (mem_filter.mpr ⟨ht, hn⟩)))
      · exact fun h => lt_of_le_of_lt (hxmax t (mem_filter.mpr ⟨ht, h⟩)) hxb
    · refine ⟨g.M, mem_insert_of_mem (mem_insert_self ..), fun t ht => ⟨?_, ?_⟩⟩
      · exact fun _ => le_of_not_gt fun hn => hb ⟨t, mem_filter.mpr ⟨ht, hn⟩⟩
      · exact fun _ => (g.bounded t ht).2
  · refine ⟨-g.M, mem_insert_self .., fun t ht => ⟨?_, ?_⟩⟩
    · exact fun h => ((g.bounded t ht).1.not_gt h).elim
    · exact fun h => (ha ⟨t, mem_filter.mpr ⟨ht, h⟩⟩).elim

end Grid

/-- Counting just one signed index gives a lower bound independent of
the number of redraws. The list L may be empty (retirement at launch).
The witness b bounds the distance to the nearest station breakpoint. -/
theorem frozen_threshold (g : Grid) (P : Finset ℝ) (L : List (Finset ℝ))
    {v : ℝ} (hv : g.Realizes v) (hP : ∀ b ∈ P, g.Realizes b) :
    ∃ b ∈ insert (-g.M) (insert g.M P),
      |v - b| ≤ ∑ t ∈ g.atoms, g.w t *
        min (g.backwards (P :: L) v t) (1 - g.backwards (P :: L) v t) := by
  obtain ⟨b, hb, hp⟩ := g.prediction P L v
  refine ⟨b, hb, ?_⟩
  have hreal : g.Realizes b := by
    rcases mem_insert.mp hb with rfl | hb
    · exact g.realizes_low
    rcases mem_insert.mp hb with rfl | hb
    · exact g.realizes_high
    · exact hP b hb
  let q := g.backwards (P :: L) v
  -- Both columns have exact known integrals. Their difference is
  -- unchanged no matter how many intermediate stations intervened.
  have hd : v - b = ∑ t ∈ g.atoms, g.w t * (q t - bit b t) := by
    unfold Grid.Realizes at hreal
    simp only [mul_sub, sum_sub_distrib, hreal, q, g.backwards_sum _ hv]
    ring
  rw [hd]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t ht => ?_)
  rw [abs_mul, abs_of_pos (g.pos t ht)]
  have hq : q t ∈ Set.Icc (0 : ℝ) 1 := g.backwards_mem _ _ ht
  change g.w t * |q t - bit b t| ≤ g.w t * min (q t) (1 - q t)
  by_cases h : t < b
  · rw [bit, ite_eq_left h, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hq.2),
      min_eq_right ((hp t ht).mp h)]
  · rw [bit, ite_eq_right h, sub_zero, abs_of_nonneg hq.1,
      min_eq_left (le_of_not_ge (mt (hp t ht).mpr h))]

section Law

variable {V : Type*} (μ : Law V) (y z : V)

/-- At fixed threshold and signed index, conditioning further on the
parent bit leaves the probability at z equal to q. Express this without
division to cover an impossible parent bit. -/
def Conditional (S : Finset μ.Ω) (q : ℝ) : Prop :=
  ∀ b : Bool, (∑ i ∈ S with μ.bit i y = b, if μ.bit i z then μ.w i else 0) =
    (∑ i ∈ S with μ.bit i y = b, μ.w i) * q

/-- Even when the parent bit depends on the incoming threshold, each
possible value of that bit pays at least the optimal prediction error. -/
lemma conditional_error {S : Finset μ.Ω} {q : ℝ} (h : Conditional μ y z S q) :
    (∑ i ∈ S, μ.w i) * min q (1 - q) ≤
      ∑ i ∈ S, if μ.bit i y = μ.bit i z then 0 else μ.w i := by
  let a := ∑ i ∈ S with μ.bit i y = false, μ.w i
  let b := ∑ i ∈ S with μ.bit i y = true, μ.w i
  have he : ∑ i ∈ S, μ.w i = a + b := by
    simp only [a, b, sum_filter, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by cases μ.bit i y <;> simp
  have ha : 0 ≤ a := sum_nonneg fun i _ => μ.pos i
  have hb : 0 ≤ b := sum_nonneg fun i _ => μ.pos i
  rw [he, add_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_left (min_le_left ..) ha)
    (mul_le_mul_of_nonneg_left (min_le_right ..) hb)).trans_eq ?_
  -- Split errors into false positives and false negatives.
  unfold a b
  rw [mul_sub, mul_one, ← h false, ← h true]
  simp only [sum_filter, ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by cases μ.bit i y <;> cases μ.bit i z <;> simp

/-- Equation `eq:refresh` for a cut law carrying the specified frozen
branch. S selects one signed index just before the first interval redraw,
and θ records the incoming threshold. The two hypotheses on its marginal
and conditional probabilities are the exact interface with the tree
sampler. No independence across stations or other signed indices is
needed in the inequality. -/
theorem frozen_law (g : Grid) (P : Finset ℝ) (L : List (Finset ℝ))
    {v : ℝ} (hv : g.Realizes v) (hP : ∀ b ∈ P, g.Realizes b)
    (N : ℕ) (S : Finset μ.Ω) (θ : μ.Ω → ℝ) (hθ : ∀ i ∈ S, θ i ∈ g.atoms)
    (hm : ∀ t ∈ g.atoms, 2 * (N : ℝ) * (∑ i ∈ S with θ i = t, μ.w i) = g.w t)
    (hc : ∀ t ∈ g.atoms, Conditional μ y z (S.filter fun i => θ i = t)
      (g.backwards (P :: L) v t)) :
    ∃ b ∈ insert (-g.M) (insert g.M P), |v - b| ≤ 2 * (N : ℝ) * μ.cost y z := by
  obtain ⟨b, hb, h⟩ := frozen_threshold g P L hv hP
  refine ⟨b, hb, h.trans ?_⟩
  let err (i : μ.Ω) := if μ.bit i y = μ.bit i z then 0 else μ.w i
  calc
    _ ≤ ∑ t ∈ g.atoms, 2 * (N : ℝ) * ∑ i ∈ S with θ i = t, err i := by
      refine sum_le_sum fun t ht => ?_
      rw [← hm t ht, mul_assoc]
      exact mul_le_mul_of_nonneg_left (conditional_error μ y z (hc t ht)) (by positivity)
    _ ≤ 2 * (N : ℝ) * μ.cost y z := by
      rw [← mul_sum, sum_fiberwise_of_maps_to hθ]
      refine mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (subset_univ S)
        fun i _ _ => ?_) (by positivity)
      unfold err
      split
      · exact le_rfl
      · exact μ.pos i

end Law

#print axioms mass_pos
#print axioms draw_nonneg
#print axioms draw_support
#print axioms draw_sum
#print axioms transport
#print axioms Grid.realizes_low
#print axioms Grid.realizes_high
#print axioms Grid.exists_grid
#print axioms Grid.average_congr
#print axioms Grid.average_sum
#print axioms Grid.average_le
#print axioms Grid.le_average
#print axioms Grid.average_antitone
#print axioms Grid.backwards_sum
#print axioms Grid.backwards_antitone
#print axioms Grid.backwards_mem
#print axioms Grid.prediction
#print axioms frozen_threshold
#print axioms conditional_error
#print axioms frozen_law

end GNRS.Assembly.Refresh
