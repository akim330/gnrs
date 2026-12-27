import Proofs.Combinatorics.GNRSProbeCones
import Proofs.Combinatorics.GNRSProbeRise
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The finite probe experiment in §5 of `Research/GNRSChangingLengths.md`

Fix one oriented window `P`. For a mesh vertex near `P 0`, padding of the
two partitions supplies the coarse cell and the lower bound on the height
of one fine cone. Apply `ProbeCones.probe_success_bound` to the reversed
arc. This gives a single successful extension on the entire arc, with
the event required by `ProbeRise.rise`. The cone extension is a
contraction even for bit outcomes outside the event. Finally sum over
independent draws of the two partition laws, the sign and the bits.
The existence of the padded partition laws remains an input.
-/

noncomputable section
namespace GNRS.ProbeLaw
open Finset ProbeCones

variable {X ι : Type*} [PseudoMetricSpace X] [DecidableEq ι]
  {P : ℝ → X} {V : Finset X} {C : Set X} {part : X → ι} {p : X}
  {ε C₀ ℓ R : ℝ}

/-- Every summand in the finite maximum satisfies the one-sided distance
inequality of `LipschitzWith.of_le_add`. The zero term is included. -/
theorem probe_lipschitz (M : Mesh X ι) (A : Finset ι) :
    LipschitzWith 1 (probe M A) := by
  apply LipschitzWith.of_le_add
  intro x y
  unfold probe
  apply max'_le
  intro z hz
  rcases mem_insert.mp hz with rfl | hz
  · apply le_add_of_le_of_nonneg _ dist_nonneg
    exact le_max' _ _ (mem_insert_self _ _)
  obtain ⟨w, hw, rfl⟩ := mem_image.mp hz
  have h : (if M.label w ∈ A then M.height w else 0) - dist w y ≤ probe M A y := by
    unfold probe
    apply le_max'
    exact mem_insert.mpr (.inr (mem_image.mpr ⟨w, hw, rfl⟩))
  change _ ≤ probe M A y + dist x y
  linarith only [dist_triangle w x y, h]

/-- Clipping bounds the maximum at *every* point, including points well
beyond the arc on which the bits are tested. -/
theorem probe_le_cap (hℓ : 0 ≤ ℓ) (A : Finset ι) (y : X) :
    probe (ofPartition V part ℓ) A y ≤ ℓ / 8 := by
  unfold probe
  apply max'_le
  intro z hz
  rcases mem_insert.mp hz with rfl | hz
  · positivity
  obtain ⟨w, _, rfl⟩ := mem_image.mp hz
  apply le_trans (sub_le_self _ dist_nonneg)
  split
  · change clippedHeight V part ℓ w ≤ _
    unfold clippedHeight
    exact min'_le _ _ (mem_insert_self _ _)
  · positivity

variable [Fintype ι]

omit [DecidableEq ι] in
/-- Event inclusion for the uniform law on bit subsets. -/
lemma fairProb_mono {E F : Finset ι → Prop} (h : ∀ A, E A → F A) :
    fairProb E ≤ fairProb F := by
  classical
  unfold fairProb
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact Nat.cast_le.mpr (card_le_card (monotone_filter_right _ fun A _ => h A))

/-- Conditional on padded partitions. The distinguished mesh vertex `p`
may be any one within the mesh error of the center. The bound applies to
the conjunction of the entire rise event and contraction of that same
realization. Only the part of the fine partition containing `p` needs the
diameter bound in this conditional statement. -/
theorem event_bound (W : ProbeRise.Window P R)
    (hε : 0 < ε) (hε' : ε ≤ 1 / 8) (hℓ : 0 < ℓ)
    (hfit : 4 * C₀ * ℓ ≤ 32 * R)
    (hmesh : ∀ s ∈ Set.Icc (-(32 * R)) 0, ∃ w ∈ V, dist (P s) w ≤ ε * ℓ / 10000)
    (hp : p ∈ V) (hd : dist (P 0) p ≤ ε * ℓ / 10000)
    (hcoarse : ∀ w ∈ V, dist p w ≤ 8 * ℓ → w ∈ C)
    (hdiam : ∀ w ∈ C, ∀ y ∈ C, dist w y ≤ C₀ * ℓ)
    (hfine : ∀ w ∈ V, dist p w ≤ ε * ℓ → part w = part p)
    (hsmall : ∀ w ∈ V, part w = part p → dist p w ≤ ℓ / 8) :
    1 / (2 : ℝ) ^ (⌈64 * C₀ / ε⌉₊ + 2) ≤ fairProb fun A =>
      ProbeRise.Event P (↑V) C (probe (ofPartition V part ℓ) A) ε C₀ ℓ R ∧
      LipschitzWith 1 (probe (ofPartition V part ℓ) A) := by
  have hεℓ := mul_pos hε hℓ
  have near : dist p (P 0) ≤ ε * ℓ / 16 := by
    rw [dist_comm]
    linarith only [hεℓ, hd]
  -- Every position used by the cone estimate lies in the original window.
  have arc (t : ℝ) (ht : t ∈ Set.Icc ℓ (4 * C₀ * ℓ)) :
      -t ∈ Set.Icc (-(32 * R)) 0 :=
    ⟨neg_le_neg (ht.2.trans hfit), neg_nonpos.mpr (hℓ.le.trans ht.1)⟩
  have hQ : LipschitzOnWith 1 (fun t => P (-t)) (Set.Icc ℓ (4 * C₀ * ℓ)) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro s hs t ht
    simpa only [Real.dist_eq, neg_sub_neg, abs_sub_comm t s] using
      W.contraction.dist_le_mul _ (arc s hs) _ (arc t ht)
  have hlower (t : ℝ) (ht : t ∈ Set.Icc ℓ (4 * C₀ * ℓ)) :
      9 / 10 * t ≤ dist (P 0) (P (-t)) := by
    have ht₀ := hℓ.le.trans ht.1
    have h := W.lower 0 ⟨by linarith only [ht₀, ht.2, hfit], le_rfl⟩ _ (arc t ht)
    rwa [zero_sub, neg_neg, abs_of_nonneg ht₀] at h
  have hcover (t : ℝ) (ht : t ∈ Set.Icc ℓ (4 * C₀ * ℓ)) :
      ∃ w ∈ V, dist (P (-t)) w ≤ ε * ℓ / 16 := by
    obtain ⟨w, hw, hdw⟩ := hmesh _ (arc t ht)
    exact ⟨w, hw, by linarith only [hdw, hεℓ]⟩
  refine (probe_success_bound hε hε' hℓ hp near hfine hsmall hQ hlower hcover).trans
    (fairProb_mono ?_)
  rintro A ⟨high, low⟩
  refine ⟨⟨⟨p, hp, hd⟩, ?_, hdiam, probe_le_cap hℓ.le A, high,
    fun v hv hv' => low v ⟨hv.1, hv'⟩⟩, probe_lipschitz _ _⟩
  -- Padding is centered at a vertex, whereas the rise test is centered at
  -- a point of the geometric realization. The spare radius covers this shift.
  intro w hw hdw
  apply hcoarse w hw
  rw [dist_comm] at hd hdw
  linarith only [dist_triangle p (P 0) w, hd, hdw, hℓ, mul_le_mul_of_nonneg_right hε' hℓ.le]

/-! ## Sampling both partitions and the sign -/

/-- A finite partition law at diameter `d` and padding radius `r`. Labels
are evaluated only on the mesh. The same law must work at every vertex,
though the subset of outcomes witnessing padding may vary with the vertex. -/
structure PartitionLaw (X κ Ω : Type*) [PseudoMetricSpace X]
    (V : Finset X) (d r π : ℝ) where
  support : Finset Ω
  weight : Ω → ℝ
  label : Ω → X → κ
  nonneg : ∀ i ∈ support, 0 ≤ weight i
  total : ∑ i ∈ support, weight i = 1
  diameter : ∀ i ∈ support, ∀ x ∈ V, ∀ y ∈ V, label i x = label i y → dist x y ≤ d
  padded : ∀ p ∈ V, ∃ I ⊆ support, π ≤ ∑ i ∈ I, weight i ∧
    ∀ i ∈ I, ∀ w ∈ V, dist p w ≤ r → label i w = label i p

variable {κ Ω Ψ : Type*} {π : ℝ}

/-- A part of the partition, restricted to subdivision vertices. -/
def PartitionLaw.cell {d r : ℝ} (D : PartitionLaw X κ Ω V d r π) (i : Ω) (x : X) :
    Set X := {w | w ∈ V ∧ D.label i w = D.label i x}

/-- Outcome coordinates in order are the sign, coarse and fine partitions,
and the set of labels whose bits are one. -/
abbrev Sample (Ω Ψ ι : Type*) := Bool × Ω × Ψ × Finset ι

variable (D : PartitionLaw X κ Ω V (C₀ * ℓ) (8 * ℓ) π)
  (F : PartitionLaw X ι Ψ V (ℓ / 8) (ε * ℓ) π)

/-- The sample space does not depend on the window or its orientation. -/
def outcomes : Finset (Sample Ω Ψ ι) :=
  (univ : Finset Bool) ×ˢ D.support ×ˢ F.support ×ˢ (univ : Finset ι).powerset

/-- Product mass. Each subset of labels and each sign have equal weight
conditional on the two partitions. -/
def weight (z : Sample Ω Ψ ι) : ℝ :=
  D.weight z.2.1 * F.weight z.2.2.1 / 2 / ((univ : Finset ι).powerset.card : ℝ)

/-- The probe uses the fine partition and bits from this one outcome. -/
def cone (z : Sample Ω Ψ ι) : X → ℝ :=
  probe (ofPartition V (F.label z.2.2.1) ℓ) z.2.2.2

omit [DecidableEq ι] in
theorem weight_nonneg (z : Sample Ω Ψ ι) (hz : z ∈ outcomes D F) :
    0 ≤ weight D F z := by
  simp only [outcomes, mem_product] at hz
  exact div_nonneg (div_nonneg (mul_nonneg (D.nonneg _ hz.2.1)
    (F.nonneg _ hz.2.2.1)) (by norm_num)) (Nat.cast_nonneg _)

omit [DecidableEq ι] in
/-- Summing out the bits first leaves one half the joint mass for each sign. -/
theorem weight_total : ∑ z ∈ outcomes D F, weight D F z = 1 := by
  have hcard : 0 < ((univ : Finset ι).powerset.card : ℝ) := by
    rw [card_powerset]
    positivity
  have hbits (b : Bool) (i : Ω) (j : Ψ) :
      ∑ A ∈ (univ : Finset ι).powerset, weight D F (b, i, j, A) =
        D.weight i * F.weight j / 2 := by
    simp only [weight, sum_const, nsmul_eq_mul]
    field_simp
  simp only [outcomes, sum_product, hbits, ← sum_div, ← mul_sum, F.total,
    mul_one, D.total, Fintype.sum_bool]
  norm_num

omit [DecidableEq ι] in
/-- Select a single sign and any two padded subfamilies. For each pair of
partitions retain a possibly different set of successful bits. Pulling the
uniform lower bound through the finite sums costs exactly the two padding
factors and one half. -/
private theorem product_bound {I : Finset Ω} {J : Finset Ψ}
    (hI : I ⊆ D.support) (hJ : J ⊆ F.support)
    (hπ : 0 ≤ π) (hi : π ≤ ∑ i ∈ I, D.weight i) (hj : π ≤ ∑ j ∈ J, F.weight j)
    (b : Bool) (E : Ω → Ψ → Finset ι → Prop) {r : ℝ} (hr : 0 ≤ r)
    (hbits : ∀ i ∈ I, ∀ j ∈ J, r ≤ fairProb (E i j)) :
    ∃ S ⊆ outcomes D F, π * π / 2 * r ≤ ∑ z ∈ S, weight D F z ∧
      ∀ z ∈ S, z.1 = b ∧ E z.2.1 z.2.2.1 z.2.2.2 := by
  classical
  let S := (({b} : Finset Bool) ×ˢ I ×ˢ J ×ˢ (univ : Finset ι).powerset).filter
    fun z => E z.2.1 z.2.2.1 z.2.2.2
  refine ⟨S, ?_, ?_, ?_⟩
  · exact (filter_subset _ _).trans (product_subset_product (subset_univ _)
      (product_subset_product hI (product_subset_product hJ (Subset.refl _))))
  · calc
      π * π / 2 * r ≤ (∑ i ∈ I, D.weight i) * (∑ j ∈ J, F.weight j) / 2 * r :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
          (mul_le_mul hi hj hπ (hπ.trans hi)) (by norm_num)) hr
      _ = ∑ i ∈ I, ∑ j ∈ J, D.weight i * F.weight j / 2 * r := by
        simp only [← sum_mul, ← sum_div, ← mul_sum]
      _ ≤ ∑ z ∈ S, weight D F z := by
        simp only [S, sum_filter, sum_product, sum_singleton]
        refine sum_le_sum fun i hii => sum_le_sum fun j hjj => ?_
        have hn := mul_nonneg (D.nonneg i (hI hii)) (F.nonneg j (hJ hjj))
        refine (mul_le_mul_of_nonneg_left (hbits i hii j hjj)
          (div_nonneg hn (by norm_num))).trans ?_
        rw [← sum_filter]
        simp only [fairProb, weight, sum_const, nsmul_eq_mul]
        exact le_of_eq (by ring)
  · intro z hz
    obtain ⟨hz, he⟩ := mem_filter.mp hz
    exact ⟨mem_singleton.mp (mem_product.mp hz).1, he⟩

/-- The joint event for §5 on a single normalized finite probability space.
For any prescribed signed height `H`, take the outcomes giving that height
and simultaneously satisfying the geometric event. The lower bound depends
only on the padding probability and the ratio `C₀ / ε`. Neither the
sample space nor its weights depend on `P`, the vertex `p`, or `H`. -/
theorem joint_event_bound (W : ProbeRise.Window P R)
    (hπ : 0 < π) (hε : 0 < ε) (hε' : ε ≤ 1 / 8)
    (hℓ : 0 < ℓ) (hR : 0 ≤ R) (hfit : 4 * C₀ * ℓ ≤ 32 * R)
    (hmesh : ∀ s ∈ Set.Icc (-(32 * R)) 0, ∃ w ∈ V, dist (P s) w ≤ ε * ℓ / 10000)
    {h H : X → ℝ} (hsign : H = h ∨ H = -h) :
    ∃ p ∈ V, ∃ S ⊆ outcomes D F,
      π * π / 2 * (1 / (2 : ℝ) ^ (⌈64 * C₀ / ε⌉₊ + 2)) ≤ ∑ z ∈ S, weight D F z ∧
      ∀ z ∈ S, (if z.1 then h else -h) = H ∧
        ProbeRise.Event P (↑V) (D.cell z.2.1 p) (cone F z) ε C₀ ℓ R ∧
        LipschitzWith 1 (cone F z) := by
  -- Fix a vertex and a sign before inspecting the random outcomes.
  obtain ⟨p, hp, hd⟩ := hmesh 0 ⟨neg_nonpos.mpr (by positivity), le_rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : Bool, (if b then h else -h) = H := by
    rcases hsign with hpos | hneg
    · exact ⟨true, hpos.symm⟩
    · exact ⟨false, hneg.symm⟩
  obtain ⟨I, hI, hi, hpad⟩ := D.padded p hp
  obtain ⟨J, hJ, hj, hfine⟩ := F.padded p hp
  let E (i : Ω) (j : Ψ) (A : Finset ι) :=
    ProbeRise.Event P (↑V) (D.cell i p) (probe (ofPartition V (F.label j) ℓ) A) ε C₀ ℓ R ∧
      LipschitzWith 1 (probe (ofPartition V (F.label j) ℓ) A)
  -- The two diameter bounds hold throughout the supports. Padding for the
  -- particular vertex only needs to hold on the selected subfamilies.
  have hbits (i) (hii : i ∈ I) (j) (hjj : j ∈ J) :
      1 / (2 : ℝ) ^ (⌈64 * C₀ / ε⌉₊ + 2) ≤ fairProb (E i j) := by
    apply event_bound W hε hε' hℓ hfit hmesh hp hd _ _ (hfine j hjj)
    · exact fun w hw heq => F.diameter j (hJ hjj) p hp w hw heq.symm
    · exact fun w hw hw' => ⟨hw, hpad i hii w hw hw'⟩
    · intro w hw y hy
      exact D.diameter i (hI hii) w hw.1 y hy.1 (hw.2.trans hy.2.symm)
  obtain ⟨S, hS, hmass, hgood⟩ := product_bound D F hI hJ hπ.le hi hj b E
    (by positivity) hbits
  refine ⟨p, hp, S, hS, hmass, ?_⟩
  intro z hz
  obtain ⟨heq, hevent⟩ := hgood z hz
  exact ⟨by rw [heq]; exact hb, hevent⟩

#print axioms probe_lipschitz
#print axioms probe_le_cap
#print axioms fairProb_mono
#print axioms event_bound
#print axioms weight_nonneg
#print axioms weight_total
#print axioms product_bound
#print axioms joint_event_bound

end GNRS.ProbeLaw
