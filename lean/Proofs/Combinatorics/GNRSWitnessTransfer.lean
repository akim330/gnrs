import Proofs.Combinatorics.GNRSRecordContact

/-!
# Moving a record witness to a nearby demand

This is the same-test implication from (6) to (3) in §4 of
`Research/GNRSChangingLengths.md`. All distances and Lipschitz bounds
refer to the original metric. We use Mathlib's `connectedComponentIn`
for the exterior, and join the two pieces of the witness at parameter
zero. The negative times traverse the recorded portion of the walk in
its chosen orientation. Positive times follow a shortest path to the
demand center. A contraction on a parameter interval has length at most
its duration there, so for nonnegative `a` the time bound at every visit
suffices for (3). We check it for every finite subdivision of each suffix.

The metric hypotheses here are independent of the construction of a
geometric graph. In particular, the existence of shortest segments and
the contraction bounds on the walk and probes are inputs.
-/

noncomputable section
open Set

namespace GNRS.WitnessTransfer

variable {X : Type*} [PseudoMetricSpace X]
  {o x y q : X} {V C : Set X} {Q : ℝ → X} {u : X → ℝ}
  {a A d κ R ℓ L z : ℝ}

/-- A shortest segment has speed at most one and reaches its endpoint
in time equal to the endpoint distance. No condition is imposed on the
parametrization outside the stated interval. -/
def HasSegments (X : Type*) [PseudoMetricSpace X] : Prop :=
  ∀ p q : X, ∃ g : ℝ → X, g 0 = p ∧ g (dist p q) = q ∧
    LipschitzOnWith 1 g (Icc 0 (dist p q))

/-- The exterior component containing the root, empty if the root
lies in the open ball. Boundary points are allowed. -/
def exterior (o x : X) (R : ℝ) : Set X :=
  connectedComponentIn {y | R ≤ dist y x} o

/-- A path certificate for (3). The two bounds on the interval are
finite real numbers. Quantifying over times retains repeated visits. -/
def Witness (o x : X) (u : X → ℝ) (a R budget : ℝ) : Prop :=
  ∃ s t : ℝ, s ≤ t ∧ ∃ P : ℝ → X, LipschitzOnWith 1 P (Icc s t) ∧
    P s ∈ exterior o x R ∧ P t = x ∧
      ∀ w ∈ Icc s t, a * (t - w) + u (P w) - u x ≤ budget

/-- A successful test in part `C` at the demand center `x` of length
`d`. Padding here refers to the initial subdivision vertex set `V`. -/
def localTest (o x : X) (V C : Set X) (u : X → ℝ) (a A d κ R : ℝ) : Prop :=
  x ∈ C ∧ (∀ v ∈ V, dist v x ≤ 100 * A * d → v ∈ C) ∧ Witness o x u a R (κ * d)

/-- Simplify Mathlib's distance inequality for a unit contraction. -/
private lemma step {P : ℝ → X} {s : Set ℝ} (hP : LipschitzOnWith 1 P s)
    {v w : ℝ} (hv : v ∈ s) (hw : w ∈ s) :
    dist (P v) (P w) ≤ |v - w| := by
  simpa only [NNReal.coe_one, one_mul, Real.dist_eq] using hP.dist_le_mul v hv w hw

/-- A time certificate bounds the deficit using any polygonal sum of
distances along a suffix, as in the definition of length by partitions.
The same path works for all suffixes and all partitions. -/
theorem Witness.suffix_partitions {budget : ℝ}
    (h : Witness o x u a R budget) (ha : 0 ≤ a) :
    ∃ s t : ℝ, s ≤ t ∧ ∃ P : ℝ → X, LipschitzOnWith 1 P (Icc s t) ∧
      P s ∈ exterior o x R ∧ P t = x ∧
      ∀ w ∈ Icc s t, ∀ n : ℕ, ∀ v : ℕ → ℝ, Monotone v → v 0 = w → v n = t →
        a * (∑ i ∈ Finset.range n, dist (P (v i)) (P (v (i + 1)))) + u (P w) - u x ≤ budget := by
  obtain ⟨s, t, hst, P, hP, hs, ht, hdef⟩ := h
  refine ⟨s, t, hst, P, hP, hs, ht, ?_⟩
  intro w hw n v hv h₀ hn
  have hmem (i : ℕ) (hi : i ≤ n) : v i ∈ Icc s t :=
    ⟨hw.1.trans (h₀.ge.trans (hv (Nat.zero_le i))), (hv hi).trans hn.le⟩
  have hlen : (∑ i ∈ Finset.range n, dist (P (v i)) (P (v (i + 1)))) ≤ t - w := by
    -- The time increments telescope even if some visits coincide.
    rw [← hn, ← h₀, ← Finset.sum_range_sub v n]
    refine Finset.sum_le_sum fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    rw [dist_comm]
    exact (step hP (hmem (i + 1) hi') (hmem i hi'.le)).trans_eq
      (abs_of_nonneg (sub_nonneg.mpr (hv (Nat.le_succ i))))
  linarith only [hdef w hw, mul_le_mul_of_nonneg_left hlen ha]

/-- Every point on a shortest segment from the root to the start `y`
of (6) is at distance at least `3R` from the record point `q`. Thus
shifting the center by at most `2R` preserves the required exterior. -/
theorem start_mem_exterior (hseg : HasSegments X)
    (hstart : 6 * R ≤ dist y q + dist o q - dist o y)
    (hnear : dist q x ≤ 2 * R) : y ∈ exterior o x R := by
  obtain ⟨g, h₀, h₁, hg⟩ := hseg o y
  have hleft : (0 : ℝ) ∈ Icc 0 (dist o y) := left_mem_Icc.mpr dist_nonneg
  have hright : dist o y ∈ Icc 0 (dist o y) := right_mem_Icc.mpr dist_nonneg
  have ho : o ∈ g '' Icc 0 (dist o y) := ⟨0, hleft, h₀⟩
  have hy : y ∈ g '' Icc 0 (dist o y) := ⟨_, hright, h₁⟩
  refine (isPreconnected_Icc.image g hg.continuousOn).subset_connectedComponentIn ho ?_ hy
  rintro _ ⟨t, ht, rfl⟩
  change R ≤ dist (g t) x
  have hl := step hg hleft ht
  have hr := step hg hright ht
  rw [h₀, zero_sub, abs_neg, abs_of_nonneg ht.1] at hl
  rw [h₁, abs_of_nonneg (sub_nonneg.mpr ht.2)] at hr
  -- The two endpoint triangle inequalities cancel the length of the segment.
  have hfar : 3 * R ≤ dist (g t) q := by
    linarith only [hl, hr, hstart, dist_triangle o (g t) q, dist_triangle y (g t) q]
  rw [dist_comm q x] at hnear
  linarith only [hfar, hnear, dist_triangle (g t) x q]

/-- Read a subinterval in either direction so that its final visit is
at time zero. No extension or regularity of the original walk is used. -/
private lemma orient (z' z : ℝ) :
    ∃ s ≤ (0 : ℝ), ∃ e : ℝ → ℝ, Isometry e ∧ e s = z' ∧ e 0 = z ∧
      MapsTo e (Icc s 0) (uIcc z' z) := by
  rcases le_total z' z with h | h
  · refine ⟨z' - z, sub_nonpos.mpr h, fun t => z + t, isometry_add_left z,
      by ring, add_zero _, ?_⟩
    intro t ht
    exact mem_uIcc_of_le (by linarith only [ht.1]) (by linarith only [ht.2])
  · refine ⟨z - z', sub_nonpos.mpr h, fun t => z + -t,
      (isometry_add_left z).comp isometry_neg, by ring, by simp, ?_⟩
    intro t ht
    exact mem_uIcc_of_ge (by linarith only [ht.2]) (by linarith only [ht.1])

/-- Glue two parametrized contractions at their common visit. For times
on opposite sides of zero, the two elapsed times add exactly. -/
private lemma glue {s t : ℝ} {f g : ℝ → X} (hs : s ≤ 0) (ht : 0 ≤ t)
    (hf : LipschitzOnWith 1 f (Icc s 0)) (hg : LipschitzOnWith 1 g (Icc 0 t))
    (hjoin : f 0 = g 0) :
    ∃ P : ℝ → X, LipschitzOnWith 1 P (Icc s t) ∧
      EqOn P f (Icc s 0) ∧ EqOn P g (Icc 0 t) := by
  let P : ℝ → X := fun v => if v ≤ 0 then f v else g v
  have hl (v : ℝ) (hv : v ≤ 0) : P v = f v := ite_eq_left hv
  have hr (v : ℝ) (hv : 0 ≤ v) : P v = g v := by
    rcases hv.eq_or_lt with rfl | h
    · exact (hl 0 le_rfl).trans hjoin
    · exact ite_eq_right (not_le.mpr h)
  refine ⟨P, LipschitzOnWith.mk_one ?_, fun _ hv => hl _ hv.2, fun _ hv => hr _ hv.1⟩
  intro v hv w hw
  wlog hvw : v ≤ w generalizing v w
  · rw [dist_comm, dist_comm v]
    exact this w hw v hv (le_of_not_ge hvw)
  rw [Real.dist_eq]
  by_cases hw₀ : w ≤ 0
  · rw [hl v (hvw.trans hw₀), hl w hw₀]
    exact step hf ⟨hv.1, hvw.trans hw₀⟩ ⟨hw.1, hw₀⟩
  by_cases hv₀ : 0 ≤ v
  · rw [hr v hv₀, hr w (hv₀.trans hvw)]
    exact step hg ⟨hv₀, hv.2⟩ ⟨hv₀.trans hvw, hw.2⟩
  have hv' := le_of_not_ge hv₀
  have hw' := le_of_not_ge hw₀
  rw [hl v hv', hr w hw']
  apply (dist_triangle _ (f 0) _).trans
  have h₁ := step hf (v := v) ⟨hv.1, hv'⟩ (right_mem_Icc.mpr hs)
  have h₂ := step hg (left_mem_Icc.mpr ht) (w := w) ⟨hw', hw.2⟩
  rw [← hjoin] at h₂
  rw [abs_of_nonpos (sub_nonpos.mpr hvw)]
  rw [abs_of_nonpos (sub_nonpos.mpr hv')] at h₁
  rw [abs_of_nonpos (sub_nonpos.mpr hw')] at h₂
  linarith only [h₁, h₂]

/-- Appending a shortest segment from `q` to `x` adds at most twice its
length to the deficit. This includes new suffixes starting inside the
segment, for which there is no record inequality to apply. -/
theorem append_segment {s budget : ℝ} {f : ℝ → X}
    (hseg : HasSegments X) (hu : LipschitzWith 1 u) (ha : a ≤ 1)
    (hs : s ≤ 0) (hf : LipschitzOnWith 1 f (Icc s 0))
    (hstart : f s ∈ exterior o x R) (hend : f 0 = q)
    (hsuf : ∀ w ∈ Icc s 0, a * (-w) + u (f w) - u q ≤ 0)
    (hcost : 2 * dist q x ≤ budget) : Witness o x u a R budget := by
  obtain ⟨g, h₀, h₁, hg⟩ := hseg q x
  obtain ⟨P, hP, hl, hr⟩ := glue hs dist_nonneg hf hg (hend.trans h₀.symm)
  refine ⟨s, dist q x, hs.trans dist_nonneg, P, hP, ?_, ?_, ?_⟩
  · rwa [hl (left_mem_Icc.mpr hs)]
  · exact (hr (right_mem_Icc.mpr dist_nonneg)).trans h₁
  have rise (v : X) : u v - u x ≤ dist v x := by
    have h := hu.dist_le_mul v x
    rw [Real.dist_eq, NNReal.coe_one, one_mul] at h
    exact (le_abs_self _).trans h
  intro w hw
  rcases le_total w 0 with hw₀ | hw₀
  · have hw' : w ∈ Icc s 0 := ⟨hw.1, hw₀⟩
    rw [hl hw']
    -- The original suffix pays for the entire time before the join.
    linarith only [hsuf w hw', rise q, hcost, mul_le_of_le_one_left
      (dist_nonneg (x := q) (y := x)) ha]
  · have hw' : w ∈ Icc 0 (dist q x) := ⟨hw₀, hw.2⟩
    rw [hr hw']
    have h := step hg hw' (right_mem_Icc.mpr dist_nonneg)
    rw [h₁, abs_of_nonpos (sub_nonpos.mpr hw.2)] at h
    -- Both remaining costs are bounded by the remaining segment time.
    linarith only [h, rise (g w), hcost, hw₀,
      mul_le_of_le_one_left (sub_nonneg.mpr hw.2) ha]

/-- From (6) to (3) for fixed outcome and part. The three distance
conditions respectively preserve the root component, bound the extra
deficit and transfer the padded ball. -/
theorem record_implies_test (hseg : HasSegments X)
    (hQ : LipschitzOnWith 1 Q (Icc 0 L)) (hu : LipschitzWith 1 u)
    (ha : a ≤ 1) (hx : x ∈ V) (hA : 0 ≤ A) (hd : 0 ≤ d)
    (hnear : dist (Q z) x ≤ 2 * R) (hcost : 2 * dist (Q z) x ≤ κ * d)
    (hfit : 100 * A * d + dist (Q z) x ≤ ℓ)
    (hz : z ∈ RecordContact.recordEvent Q o V C (u ∘ Q) a R ℓ L) :
    localTest o x V C u a A d κ R := by
  obtain ⟨hz₀, hpad, z', hz', hstart, hsuf⟩ := hz
  -- Since the center is itself a subdivision vertex, this is its own part.
  have ball (v : X) (hv : v ∈ V) (hvx : dist v x ≤ 100 * A * d) : v ∈ C := by
    apply hpad v hv
    rw [dist_comm (Q z) x] at hfit
    linarith only [dist_triangle v x (Q z), hvx, hfit]
  refine ⟨ball x hx (by rw [dist_self]; positivity), ball, ?_⟩
  obtain ⟨s, hs, e, he, he₀, he₁, hemap⟩ := orient z' z
  have hmap : MapsTo e (Icc s 0) (Icc 0 L) :=
    fun _ ht => uIcc_subset_Icc hz' hz₀ (hemap ht)
  have hf : LipschitzOnWith 1 (Q ∘ e) (Icc s 0) := by
    simpa only [one_mul] using hQ.comp he.lipschitzWith.lipschitzOnWith hmap
  refine append_segment hseg hu ha hs hf ?_ (congrArg Q he₁) ?_ hcost
  · rw [Function.comp_apply, he₀]
    exact start_mem_exterior hseg hstart hnear
  · intro w hw
    have htime : |z - e w| = -w := by
      rw [← he₁, ← Real.dist_eq, he.dist_eq, Real.dist_eq, zero_sub, abs_neg,
        abs_of_nonpos hw.2]
    have h := hsuf (e w) (hemap hw)
    rw [htime] at h
    exact h

/-- Numerical hypotheses needed by the block argument. The scale of the
selected center is `r`, the test scale is `R`, and `scaleFactor` here denotes the
factor `2^(-n)`. The bounds in §1 imply these inequalities with slack. -/
theorem transfer_bounds {M J W b r scaleFactor : ℝ}
    (hA : 1 ≤ A) (hκ₀ : 0 ≤ κ) (hκ : κ ≤ 1) (hM : 1 ≤ M) (hW : 0 ≤ W)
    (hb : 4 * b ≤ κ) (hJ : 100 * A ≤ J * W)
    (hr : 0 ≤ r) (hrd : r ≤ d) (hclose : dist (Q z) x ≤ 2 * b * r)
    (hfar : M * d < R) (hlong : 2 * J * d ≤ scaleFactor * R) :
    dist (Q z) x ≤ 2 * R ∧ 2 * dist (Q z) x ≤ κ * d ∧
      100 * A * d + dist (Q z) x ≤ W * scaleFactor * R := by
  have hd := hr.trans hrd
  have hcost : 2 * dist (Q z) x ≤ κ * d := by
    -- The choice of b bounds the cost first in terms of the base radius.
    linarith only [hclose, mul_le_mul_of_nonneg_right hb hr,
      mul_le_mul_of_nonneg_left hrd hκ₀]
  have hsmall := mul_le_of_le_one_left hd hκ
  refine ⟨?_, hcost, ?_⟩
  · linarith only [hd, hcost, hsmall, hfar, le_mul_of_one_le_left hd hM]
  · linarith only [hd, hcost, hsmall, le_mul_of_one_le_left hd hA,
      mul_le_mul_of_nonneg_left hlong hW, mul_le_mul_of_nonneg_right hJ hd]

/-- The event in §4 is a union over the parts of the sampled partition.
The probe for a given part is defined on the whole space. The position
set plays the role of `E i` in `RecordContact.window_of_successful_probes`. -/
def recordPositions (Q : ℝ → X) (o : X) (V : Set X) (parts : Set (Set X))
    (probe : Set X → X → ℝ) (a R ℓ L : ℝ) : Set ℝ :=
  {z | ∃ C ∈ parts, z ∈ RecordContact.recordEvent Q o V C (probe C ∘ Q) a R ℓ L}

/-- With finitely many parts the union remains Borel. Here the walk
may use the constant extension at its endpoints, as in §5. -/
theorem measurableSet_recordPositions {parts : Set (Set X)} {probe : Set X → X → ℝ}
    (hV : V.Finite) (hparts : parts.Finite) (hQ : Continuous Q)
    (hu : ∀ C ∈ parts, Continuous (probe C)) :
    MeasurableSet (recordPositions Q o V parts probe a R ℓ L) := by
  have heq : recordPositions Q o V parts probe a R ℓ L =
      ⋃ C ∈ parts, RecordContact.recordEvent Q o V C (probe C ∘ Q) a R ℓ L := by
    ext z
    simp only [recordPositions, mem_ofPred_eq, mem_iUnion, exists_prop]
  rw [heq]
  exact MeasurableSet.biUnion hparts.countable fun C hC =>
    RecordContact.measurableSet_recordEvent hV hQ ((hu C hC).comp hQ)

/-- Sampled outcomes satisfying the demand test for the part of `x`. -/
def successes {Ω : Type*} (o x : X) (V : Set X) (parts : Ω → Set (Set X))
    (probe : Ω → Set X → X → ℝ) (a A d κ R : ℝ) : Set Ω :=
  {i | ∃ C ∈ parts i, localTest o x V C (probe i C) a A d κ R}

/-- The comparison `P_{R,n}(z) ≤ p_{R,n,k}` used by
`GNRS.RecordBlocks.Selected.transfer`. Substitute `2^(-n)` for `scaleFactor`
and `W_*` for `W`. Both sums use precisely the same outcomes, masses,
parts and probes. No normalization of the nonnegative masses is needed. -/
theorem record_probability_le_success {Ω : Type*}
    {T : Finset Ω} {p : Ω → ℝ} {parts : Ω → Set (Set X)} {probe : Ω → Set X → X → ℝ}
    {M J W b r scaleFactor : ℝ}
    (hseg : HasSegments X) (hQ : LipschitzOnWith 1 Q (Icc 0 L))
    (hp : ∀ i ∈ T, 0 ≤ p i) (hu : ∀ i ∈ T, ∀ C ∈ parts i, LipschitzWith 1 (probe i C))
    (ha : a ≤ 1) (hx : x ∈ V)
    (hA : 1 ≤ A) (hκ₀ : 0 ≤ κ) (hκ : κ ≤ 1) (hM : 1 ≤ M) (hW : 0 ≤ W)
    (hb : 4 * b ≤ κ) (hJ : 100 * A ≤ J * W)
    (hr : 0 ≤ r) (hrd : r ≤ d) (hclose : dist (Q z) x ≤ 2 * b * r)
    (hfar : M * d < R) (hlong : 2 * J * d ≤ scaleFactor * R) :
    (∑ i ∈ T, (recordPositions Q o V (parts i) (probe i) a R (W * scaleFactor * R) L).indicator
      (fun _ => p i) z) ≤ ∑ i ∈ T, (successes o x V parts probe a A d κ R).indicator p i := by
  obtain ⟨hnear, hcost, hfit⟩ :=
    transfer_bounds hA hκ₀ hκ hM hW hb hJ hr hrd hclose hfar hlong
  refine Finset.sum_le_sum fun i hi => ?_
  by_cases hz : z ∈ recordPositions Q o V (parts i) (probe i) a R (W * scaleFactor * R) L
  · rw [indicator_of_mem hz]
    obtain ⟨C, hC, hrec⟩ := hz
    -- Use exactly the part that gave this record, with the same probe.
    have hs : i ∈ successes o x V parts probe a A d κ R :=
      ⟨C, hC, record_implies_test hseg hQ (hu i hi C hC) ha hx
        (zero_le_one.trans hA) (hr.trans hrd) hnear hcost hfit hrec⟩
    rw [indicator_of_mem hs]
  · rw [indicator_of_notMem hz]
    by_cases hs : i ∈ successes o x V parts probe a A d κ R
    · rw [indicator_of_mem hs]
      exact hp i hi
    · rw [indicator_of_notMem hs]

#print axioms Witness.suffix_partitions
#print axioms start_mem_exterior
#print axioms append_segment
#print axioms record_implies_test
#print axioms transfer_bounds
#print axioms measurableSet_recordPositions
#print axioms record_probability_le_success

end GNRS.WitnessTransfer
