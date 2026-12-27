import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A probe on a whole backward arc

Section 5 of `Research/GNRSChangingLengths.md` samples one bit per part of
the fine partition. The dangerous labels are determined *before* sampling
bits, using all possible cones on the whole closed arc. A single mesh
vertex near the first of two close positions identifies the label at both.
This gives a packing bound in the parameter interval, including its endpoints.

Throughout this file `Q v` denotes the graph point at backward displacement
`v` from the center. No injectivity of the parametrization is needed.
-/

noncomputable section
namespace GNRS.ProbeCones
open Finset

variable {X ι : Type*} [PseudoMetricSpace X]

/-- Mesh vertices, their part labels and their cone heights with all bits on.
Only vertices in the mesh are used to evaluate the last two functions. -/
structure Mesh (X ι : Type*) [PseudoMetricSpace X] where
  vertices : Finset X
  label : X → ι
  height : X → ℝ
  /-- The distance to any vertex outside the part bounds the height. -/
  outside : ∀ w ∈ vertices, ∀ v ∈ vertices, label w ≠ label v → height w ≤ dist w v

variable (M : Mesh X ι) {ε ℓ C : ℝ} {Q : ℝ → X}

/-- A cone with label `i` exceeds the threshold `r` at `x`. -/
def Reaches (r : ℝ) (i : ι) (x : X) : Prop :=
  ∃ w ∈ M.vertices, M.label w = i ∧ r < M.height w - dist w x

/-- Every mesh vertex near the point of a large cone has that cone's label. -/
lemma label_of_reaches {r : ℝ} {i : ι} {x v : X}
    (h : Reaches M r i x) (hv : v ∈ M.vertices) (hd : dist x v ≤ r) :
    M.label v = i := by
  obtain ⟨w, hw, rfl, hcone⟩ := h
  by_contra hne
  have hbound := M.outside w hw v hv (Ne.symm hne)
  linarith only [hd, hbound, hcone, dist_triangle w x v]

/-- A mesh at spacing `εℓ/16` distinguishes the parts of all large cones.
Use a single vertex near `Q s` for both positions. -/
lemma same_label_of_close {i j : ι} {s t : ℝ}
    (hs : Reaches M (ε * ℓ / 4) i (Q s)) (ht : Reaches M (ε * ℓ / 4) j (Q t))
    (hmesh : ∃ v ∈ M.vertices, dist (Q s) v ≤ ε * ℓ / 16)
    (hQ : dist (Q t) (Q s) ≤ |t - s|) (hclose : |t - s| ≤ ε * ℓ / 16) :
    i = j := by
  obtain ⟨v, hv, hd⟩ := hmesh
  have hnonneg := dist_nonneg (x := Q s) (y := v)
  have hi := label_of_reaches M hs hv (by linarith only [hd, hnonneg])
  have hj := label_of_reaches M ht hv (by
    linarith only [hQ, hclose, hd, hnonneg, dist_triangle (Q t) (Q s) v])
  exact hi.symm.trans hj

/-- Two nonnegative positions with the same integer bin lie less than
one bin width apart. -/
private lemma close_of_floor_eq {s t δ : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hδ : 0 < δ)
    (heq : ⌊t / δ⌋₊ = ⌊s / δ⌋₊) : |t - s| < δ := by
  have h₁ := Nat.floor_le (div_nonneg hs hδ.le)
  have h₂ := Nat.floor_le (div_nonneg ht hδ.le)
  have h₃ := Nat.lt_floor_add_one (s / δ)
  have h₄ := Nat.lt_floor_add_one (t / δ)
  rw [heq] at h₂ h₄
  rw [abs_sub_lt_iff]
  constructor
  · linarith only [(le_div_iff₀ hδ).mp h₁, (div_lt_iff₀ hδ).mp h₄]
  · linarith only [(le_div_iff₀ hδ).mp h₂, (div_lt_iff₀ hδ).mp h₃]

variable [Fintype ι]

/-- Parts producing at least one large cone on the specified arc, with
all bits provisionally on. The test quantifies over real positions. -/
def largeLabels (Q : ℝ → X) (ε ℓ C : ℝ) : Finset ι := by
  classical
  exact univ.filter fun i =>
    ∃ t ∈ Set.Icc ℓ (4 * C * ℓ), Reaches M (ε * ℓ / 4) i (Q t)

lemma mem_largeLabels {i : ι} :
    i ∈ largeLabels M Q ε ℓ C ↔
      ∃ t ∈ Set.Icc ℓ (4 * C * ℓ), Reaches M (ε * ℓ / 4) i (Q t) := by
  classical
  simp only [largeLabels, mem_filter, mem_univ, true_and]

/-- Packing of large-cone labels in §5. Map each label to the bin of
one witnessing position. The right endpoint may start the final bin. -/
theorem card_largeLabels_le (hε : 0 < ε) (hℓ : 0 < ℓ)
    (hQ : LipschitzOnWith 1 Q (Set.Icc ℓ (4 * C * ℓ)))
    (hmesh : ∀ t ∈ Set.Icc ℓ (4 * C * ℓ), ∃ v ∈ M.vertices, dist (Q t) v ≤ ε * ℓ / 16) :
    (largeLabels M Q ε ℓ C).card ≤ ⌈64 * C / ε⌉₊ + 1 := by
  classical
  have hw : ∀ i ∈ largeLabels M Q ε ℓ C,
      ∃ t ∈ Set.Icc ℓ (4 * C * ℓ), Reaches M (ε * ℓ / 4) i (Q t) :=
    fun _ hi => (mem_largeLabels M).mp hi
  choose! t ht hreach using hw
  let δ := ε * ℓ / 16
  have hδ : 0 < δ := by unfold δ; positivity
  rw [← Nat.card_Iic]
  apply card_le_card_of_injOn (fun i => ⌊t i / δ⌋₊)
  · intro i hi
    apply mem_Iic.mpr
    apply Nat.floor_le_of_le
    calc
      t i / δ ≤ (4 * C * ℓ) / δ := div_le_div_of_nonneg_right (ht i hi).2 hδ.le
      _ = 64 * C / ε := by unfold δ; field_simp; ring
      _ ≤ _ := Nat.le_ceil _
  · intro i hi j hj heq
    have hdist : dist (Q (t j)) (Q (t i)) ≤ |t j - t i| := by
      simpa only [NNReal.coe_one, one_mul, Real.dist_eq] using
        hQ.dist_le_mul (t j) (ht j hj) (t i) (ht i hi)
    have hclose := close_of_floor_eq (hℓ.le.trans (ht i hi).1)
      (hℓ.le.trans (ht j hj).1) hδ heq.symm
    exact same_label_of_close M (hreach i hi) (hreach j hj)
      (hmesh _ (ht i hi)) hdist hclose.le

/-! ## A single bit choice for the whole arc -/

/-- Independent fair bits represented by a uniformly chosen subset of
the finite label type. The event may quantify over all positions. -/
def fairProb (P : Finset ι → Prop) : ℝ := by
  classical
  exact (((univ : Finset ι).powerset.filter P).card : ℝ) /
    ((univ : Finset ι).powerset.card : ℝ)

variable [DecidableEq ι]

/-- A sufficient pattern prescribing one bit on and the bits of `bad` off
costs one factor of two per prescribed label. The remaining bits are free. -/
theorem fairProb_ge_of_forced (P : Finset ι → Prop) (bad : Finset ι) (i : ι)
    (hi : i ∉ bad) (hforce : ∀ A, i ∈ A → (∀ j ∈ bad, j ∉ A) → P A) :
    1 / (2 : ℝ) ^ (bad.card + 1) ≤ fairProb P := by
  classical
  let free := univ \ insert i bad
  have hfree : ∀ A ∈ free.powerset, i ∉ A := by
    intro A hA hmem
    exact (mem_sdiff.mp (mem_powerset.mp hA hmem)).2 (mem_insert_self _ _)
  -- Every free choice gives a different favorable outcome by inserting `i`.
  have hcount : free.powerset.card ≤ ((univ : Finset ι).powerset.filter P).card := by
    apply card_le_card_of_injOn (fun A => insert i A)
    · intro A hA
      refine mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),
        hforce _ (mem_insert_self _ _) ?_⟩
      intro j hj hmem
      rcases mem_insert.mp hmem with hji | hjA
      · exact hi (hji ▸ hj)
      · exact (mem_sdiff.mp (mem_powerset.mp hA hjA)).2 (mem_insert.mpr (.inr hj))
    · intro A hA B hB heq
      simpa only [erase_insert (hfree A hA), erase_insert (hfree B hB)] using
        congrArg (fun U : Finset ι => U.erase i) heq
  -- The full sample space has exactly `2 ^ (bad.card + 1)` times as
  -- many elements as the space of free choices.
  have hsize : free.card + (bad.card + 1) = (univ : Finset ι).card := by
    rw [← card_insert_of_notMem hi]
    exact card_sdiff_add_card_eq_card (subset_univ _)
  have htotal : (univ : Finset ι).powerset.card = free.powerset.card * 2 ^ (bad.card + 1) := by
    rw [card_powerset, card_powerset, ← pow_add, hsize]
  have hpos : 0 < ((univ : Finset ι).powerset.card : ℝ) := by
    rw [card_powerset]
    positivity
  unfold fairProb
  rw [div_le_div_iff₀ (by positivity) hpos, one_mul]
  exact_mod_cast htotal.le.trans (Nat.mul_le_mul_right _ hcount)

/-- The §2 function `k` at a graph point, with precisely the labels of `A`
switched on. The inserted zero also treats an empty mesh. -/
def probe (A : Finset ι) (x : X) : ℝ :=
  (insert 0 (M.vertices.image fun w =>
    (if M.label w ∈ A then M.height w else 0) - dist w x)).max' ⟨0, mem_insert_self _ _⟩

/-- If all dangerous bits are off, the *same* probe is small on the
entire arc, with no dependence on any choice of a witnessing position. -/
lemma probe_le_of_off {A : Finset ι} (hεℓ : 0 ≤ ε * ℓ)
    (hoff : ∀ i ∈ largeLabels M Q ε ℓ C, i ∉ A) :
    ∀ t ∈ Set.Icc ℓ (4 * C * ℓ), probe M A (Q t) ≤ ε * ℓ / 4 := by
  intro t ht
  apply max'_le
  intro y hy
  rcases mem_insert.mp hy with rfl | hy
  · exact div_nonneg hεℓ (by norm_num)
  obtain ⟨w, hw, rfl⟩ := mem_image.mp hy
  split
  · rename_i hon
    by_contra! h
    exact hoff (M.label w) ((mem_largeLabels M).mpr ⟨t, ht, w, hw, rfl, h⟩) hon
  · linarith only [hεℓ, dist_nonneg (x := w) (y := Q t)]

omit [Fintype ι] in
/-- A single nearby mesh vertex suffices to give the required peak. -/
lemma probe_ge_of_on {A : Finset ι} {p q : X} (hp : p ∈ M.vertices)
    (hnear : dist p q ≤ ε * ℓ / 16) (hpad : ε * ℓ ≤ M.height p)
    (hon : M.label p ∈ A) : 9 / 10 * ε * ℓ ≤ probe M A q := by
  have hcone : 9 / 10 * ε * ℓ ≤ (if M.label p ∈ A then M.height p else 0) - dist p q := by
    rw [ite_eq_left hon]
    linarith only [hpad, hnear, dist_nonneg (x := p) (y := q)]
  apply hcone.trans
  unfold probe
  apply le_max'
  exact mem_insert.mpr (.inr (mem_image.mpr ⟨p, hp, rfl⟩))

/-- For a designated label outside the dangerous set, the probability
of keeping it on and switching off *all* dangerous labels is at least
a constant depending only on the ratio `C / ε`. -/
theorem forced_bits_bound (hε : 0 < ε) (hℓ : 0 < ℓ)
    (hQ : LipschitzOnWith 1 Q (Set.Icc ℓ (4 * C * ℓ)))
    (hmesh : ∀ t ∈ Set.Icc ℓ (4 * C * ℓ), ∃ v ∈ M.vertices, dist (Q t) v ≤ ε * ℓ / 16)
    {i : ι} (hi : i ∉ largeLabels M Q ε ℓ C)
    {P : Finset ι → Prop}
    (hforce : ∀ A, i ∈ A → (∀ j ∈ largeLabels M Q ε ℓ C, j ∉ A) → P A) :
    1 / (2 : ℝ) ^ (⌈64 * C / ε⌉₊ + 2) ≤ fairProb P := by
  have hcard := card_largeLabels_le M hε hℓ hQ hmesh
  refine le_trans ?_ (fairProb_ge_of_forced P _ i hi hforce)
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ hcard))

/-! ## The actual clipped heights and the peak at the center -/

omit [Fintype ι] [DecidableEq ι] in
/-- No cone from the part of the center vertex can reach the arc. Here
`hlower` is the center-to-arc instance of (8). Only the diameter bound
for this one part is needed. -/
private lemma center_cones_small {p q : X} (hℓ : 0 < ℓ) (hε : ε ≤ 1 / 8)
    (hnear : dist p q ≤ ε * ℓ / 16)
    (hdiam : ∀ w ∈ M.vertices, M.label w = M.label p → dist p w ≤ ℓ / 8)
    (hcap : ∀ w ∈ M.vertices, M.height w ≤ ℓ / 8)
    {t : ℝ} (ht : ℓ ≤ t) (hlower : 9 / 10 * t ≤ dist q (Q t))
    {w : X} (hw : w ∈ M.vertices) (heq : M.label w = M.label p) :
    M.height w - dist w (Q t) ≤ 0 := by
  have hnear' := hnear
  rw [dist_comm] at hnear'
  linarith only [hℓ, mul_le_mul_of_nonneg_right hε hℓ.le, ht, hlower,
    hnear', hdiam w hw heq, hcap w hw, dist_triangle q p (Q t), dist_triangle p w (Q t)]

omit [Fintype ι] in
/-- Distance to the complement in the finite mesh, clipped at `ℓ/8`.
Inserting the cap handles a part containing every vertex. -/
def clippedHeight (V : Finset X) (part : X → ι) (ℓ : ℝ) (w : X) : ℝ :=
  (insert (ℓ / 8) ((V.filter fun v => part w ≠ part v).image (dist w))).min'
    ⟨ℓ / 8, mem_insert_self _ _⟩

omit [Fintype ι] in
/-- Realize the all-on mesh of §2 using a finite labeled partition. -/
def ofPartition (V : Finset X) (part : X → ι) (ℓ : ℝ) : Mesh X ι where
  vertices := V
  label := part
  height := clippedHeight V part ℓ
  outside := by
    intro w _ v hv hne
    unfold clippedHeight
    apply min'_le
    exact mem_insert.mpr (.inr (mem_image.mpr ⟨v, mem_filter.mpr ⟨hv, hne⟩, rfl⟩))

omit [Fintype ι] in
/-- Padding at the vertex `p` gives a lower bound on its clipped height. -/
lemma le_clippedHeight_of_padded {V : Finset X} {part : X → ι} {p : X}
    (hℓ : 0 < ℓ) (hε : ε ≤ 1 / 8)
    (hpad : ∀ v ∈ V, dist p v ≤ ε * ℓ → part v = part p) :
    ε * ℓ ≤ clippedHeight V part ℓ p := by
  unfold clippedHeight
  apply le_min'
  intro y hy
  rcases mem_insert.mp hy with rfl | hy
  · linarith only [mul_le_mul_of_nonneg_right hε hℓ.le]
  obtain ⟨v, hv, rfl⟩ := mem_image.mp hy
  obtain ⟨hv, hne⟩ := mem_filter.mp hv
  exact le_of_not_ge fun hd => hne (hpad v hv hd).symm

/-- The joint middle event in §5, conditional on a fixed fine partition
padded at a mesh vertex `p` close to the center `q`. The probability is
over the fair bits alone. The conclusion concerns one and the same
realized extension at the center and at every point on the backward arc. -/
theorem probe_success_bound {V : Finset X} {part : X → ι} {p q : X}
    (hε : 0 < ε) (hε' : ε ≤ 1 / 8) (hℓ : 0 < ℓ)
    (hp : p ∈ V) (hnear : dist p q ≤ ε * ℓ / 16)
    (hpad : ∀ v ∈ V, dist p v ≤ ε * ℓ → part v = part p)
    (hdiam : ∀ w ∈ V, part w = part p → dist p w ≤ ℓ / 8)
    (hQ : LipschitzOnWith 1 Q (Set.Icc ℓ (4 * C * ℓ)))
    (hlower : ∀ t ∈ Set.Icc ℓ (4 * C * ℓ), 9 / 10 * t ≤ dist q (Q t))
    (hmesh : ∀ t ∈ Set.Icc ℓ (4 * C * ℓ), ∃ v ∈ V, dist (Q t) v ≤ ε * ℓ / 16) :
    1 / (2 : ℝ) ^ (⌈64 * C / ε⌉₊ + 2) ≤
      fairProb fun A =>
        9 / 10 * ε * ℓ ≤ probe (ofPartition V part ℓ) A q ∧
        ∀ t ∈ Set.Icc ℓ (4 * C * ℓ), probe (ofPartition V part ℓ) A (Q t) ≤ ε * ℓ / 4 := by
  let D := ofPartition V part ℓ
  have hcap : ∀ w ∈ D.vertices, D.height w ≤ ℓ / 8 := by
    intro w _
    change clippedHeight V part ℓ w ≤ _
    unfold clippedHeight
    apply min'_le
    exact mem_insert_self _ _
  have hi : part p ∉ largeLabels D Q ε ℓ C := by
    intro h
    obtain ⟨t, ht, w, hw, heq, hcone⟩ := (mem_largeLabels D).mp h
    have hsmall := center_cones_small D hℓ hε' hnear hdiam hcap ht.1 (hlower t ht) hw heq
    exact (not_lt_of_ge (hsmall.trans (by positivity))) hcone
  apply forced_bits_bound D hε hℓ hQ hmesh hi
  intro A hon hoff
  exact ⟨probe_ge_of_on D hp hnear (le_clippedHeight_of_padded hℓ hε' hpad) hon,
    probe_le_of_off D (mul_pos hε hℓ).le hoff⟩

end GNRS.ProbeCones

#print axioms GNRS.ProbeCones.label_of_reaches
#print axioms GNRS.ProbeCones.same_label_of_close
#print axioms GNRS.ProbeCones.mem_largeLabels
#print axioms GNRS.ProbeCones.card_largeLabels_le
#print axioms GNRS.ProbeCones.fairProb_ge_of_forced
#print axioms GNRS.ProbeCones.probe_le_of_off
#print axioms GNRS.ProbeCones.probe_ge_of_on
#print axioms GNRS.ProbeCones.forced_bits_bound
#print axioms GNRS.ProbeCones.le_clippedHeight_of_padded
#print axioms GNRS.ProbeCones.probe_success_bound
