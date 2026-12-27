import Proofs.Combinatorics.GNRSAssemblyCellLaw
import Proofs.Combinatorics.GNRSAssemblyCoreScalar

/-!
# Centering the random bit field in one assembly piece

For the flatness estimate of §7, subtract the mean of the weighted bit
field, then multiply by δ/16. The mean moves by at most twice the
distance. When a height increment is steep, the bit cannot drop on a
positive row, so centering cannot reverse the height order. When the
increment is small, use the expected variation instead. All estimates
use one sample space for the piece.
-/

noncomputable section
namespace GNRS.Assembly.Core
open Finset Cells SimpleGraph Metric

variable {V ι W : Type*} [MetricSpace V] (P : Family V ι) (L : Law V)
  (one : L.mass = 1) {x y : V} {j : ι} {δ α β D : ℝ}

/-- The weighted indicator of the marked bit at each vertex. -/
def raw (one : L.mass = 1) : Draw V where
  Ω := L.Ω
  finite := L.finite
  w := L.w
  pos := L.pos
  total := one
  f i v := if L.bit i v then P.weight v else 0

/-- The perturbation at scale δ has zero mean at every vertex. -/
def center (one : L.mass = 1) (δ : ℝ) : Draw V :=
  { raw P L one with f := fun i x => δ / 16 * ((raw P L one).f i x - (raw P L one).mean x) }

lemma centered (δ : ℝ) (v : V) : (center P L one δ).mean v = 0 := by
  let A := raw P L one
  change (∑ i, A.w i * (δ / 16 * (A.f i v - A.mean v))) = 0
  simp_rw [mul_left_comm (A.w _) (δ / 16)]
  rw [← mul_sum]
  simp_rw [mul_sub]
  rw [sum_sub_distrib,← sum_mul,A.total,one_mul]
  change δ / 16 * (A.mean v - A.mean v) = 0
  rw [sub_self,mul_zero]

lemma raw_range (i : L.Ω) (x : V) :
    0 ≤ (raw P L one).f i x ∧ (raw P L one).f i x ≤ P.weight x := by
  change 0 ≤ (if L.bit i x then P.weight x else 0) ∧
    (if L.bit i x then P.weight x else 0) ≤ P.weight x
  split
  · exact ⟨P.nonneg x, le_rfl⟩
  · exact ⟨le_rfl, P.nonneg x⟩

/-- Both the bit and its mean lie in the same interval, even on
a zero-weight row. No further factor two is lost upon centering. -/
lemma point_bound (hδ : 0 < δ) (hs : δ ≤ 1) (i : L.Ω) (x : V) :
    |(center P L one δ).f i x| ≤ P.weight x := by
  let A := raw P L one
  have lo : 0 ≤ A.mean x := sum_nonneg fun t _ =>
    mul_nonneg (A.pos t) (raw_range P L one t x).1
  have hi : A.mean x ≤ P.weight x := by
    have e := sum_le_sum (s := univ) fun t _ =>
      mul_le_mul_of_nonneg_left (raw_range P L one t x).2 (A.pos t)
    change A.mean x ≤ ∑ t : A.Ω, A.w t * P.weight x at e
    rw [← sum_mul,A.total,one_mul] at e
    exact e
  change |δ / 16 * (A.f i x - A.mean x)| ≤ _
  rw [abs_mul,abs_of_pos (by positivity : 0 < δ / 16)]
  apply (mul_le_of_le_one_left (abs_nonneg _) (by linarith only [hs] : δ / 16 ≤ 1)).trans
  have row : 0 ≤ A.f i x ∧ A.f i x ≤ P.weight x := raw_range P L one i x
  exact abs_le.mpr ⟨by linarith only [row,hi],by linarith only [row,lo]⟩

/-- When both vertices lie in a cell of radius R, a changed bit
costs at most R. An unchanged bit costs at most the distance. -/
lemma raw_within (hx : x ∈ P.cell j) (hy : y ∈ P.cell j)
    (cost : L.cost x y ≤ dist x y / P.size j) :
    (raw P L one).variation x y ≤ 2 * dist x y := by
  rw [Draw.variation_eq]
  have row (i : L.Ω) :
      L.w i * |(raw P L one).f i x - (raw P L one).f i y| ≤
        L.w i * dist x y + (if L.bit i x = L.bit i y then 0 else L.w i) * P.size j := by
    have a := P.le_size hx
    have b := P.le_size hy
    have nn := mul_nonneg (L.pos i) (dist_nonneg (x := x) (y := y))
    simp only [raw]
    cases L.bit i x <;> cases L.bit i y <;>
      simp [abs_of_nonneg (P.nonneg x),abs_of_nonneg (P.nonneg y)]
    all_goals first
      | exact nn
      | exact mul_le_mul_of_nonneg_left (P.lip x y) (L.pos _)
      | exact le_add_of_nonneg_of_le nn (mul_le_mul_of_nonneg_left a (L.pos _))
      | exact le_add_of_nonneg_of_le nn (mul_le_mul_of_nonneg_left b (L.pos _))
  have e := sum_le_sum (s := univ) fun i _ => row i
  unfold Law.mass at one
  rw [sum_add_distrib,← sum_mul,← sum_mul,one,one_mul] at e
  exact e.trans ((add_le_add le_rfl ((le_div_iff₀ (P.pos j)).mp cost)).trans_eq (two_mul _).symm)

/-- A point with no shared cell has weight at most the distance,
including the case of an uncovered point. -/
lemma outside_bound (apart : ¬ ∃ j, x ∈ P.cell j ∧ y ∈ P.cell j) :
    P.weight x ≤ dist x y := by
  by_cases covered : ∃ j, x ∈ P.cell j
  · obtain ⟨j,hx⟩ := covered
    exact P.across hx fun hy => apart ⟨j,hx,hy⟩
  rw [P.outside (not_exists.mp covered)]
  exact dist_nonneg

#print axioms centered
#print axioms raw_range
#print axioms point_bound
#print axioms raw_within
#print axioms outside_bound

/-- Global expected variation, including pairs across cells. -/
lemma raw_bound (within : ∀ j, x ∈ P.cell j → y ∈ P.cell j →
    L.cost x y ≤ dist x y / P.size j) :
    (raw P L one).variation x y ≤ 2 * dist x y := by
  by_cases pair : ∃ j, x ∈ P.cell j ∧ y ∈ P.cell j
  · obtain ⟨j,hx,hy⟩ := pair
    exact raw_within P L one hx hy (within j hx hy)
  have left := outside_bound P pair
  have right := outside_bound P (x := y) (y := x) (by
    rintro ⟨j,hy,hx⟩
    exact pair ⟨j,hx,hy⟩)
  rw [dist_comm] at right
  apply Draw.variation_le
  intro i
  have l := raw_range P L one i x
  have r := raw_range P L one i y
  exact abs_le.mpr ⟨by linarith only [left,right,l,r],by linarith only [left,right,l,r]⟩

/-- On a steep edge, every positive row has at most the weight
increment in the forbidden direction. For distinct cells the lower
endpoint's entire weight is already small. -/
lemma raw_step (drop : ∀ j, x ∈ P.cell j → y ∈ P.cell j → L.dropMass x y ≤ 0)
    (i : L.Ω) (hi : 0 < L.w i) : (raw P L one).f i x - (raw P L one).f i y ≤ dist x y := by
  by_cases pair : ∃ j, x ∈ P.cell j ∧ y ∈ P.cell j
  · obtain ⟨j,hx,hy⟩ := pair
    have no : ¬ (L.bit i x = true ∧ L.bit i y = false) := by
      intro bad
      have e : (if L.bit i x = true ∧ L.bit i y = false then L.w i else 0) ≤ L.dropMass x y :=
        single_le_sum (f := fun t => if L.bit t x = true ∧ L.bit t y = false then L.w t else 0)
          (fun t _ => by split; exact L.pos t; exact le_rfl) (mem_univ i)
      rw [ite_eq_left bad] at e
      exact hi.not_ge (e.trans (drop j hx hy))
    by_cases xi : L.bit i x = true
    · have yi : L.bit i y = true := by
        cases eq : L.bit i y
        · exact (no ⟨xi,eq⟩).elim
        · rfl
      simpa only [raw,xi,yi,ite_true] using (show P.weight x - P.weight y ≤ dist x y from
        (le_abs_self _).trans (P.lip x y))
    have eq : (raw P L one).f i x = 0 := ite_eq_right xi
    rw [eq,zero_sub]
    exact (neg_nonpos.mpr (raw_range P L one i y).1).trans dist_nonneg
  exact (sub_le_self _ (raw_range P L one i y).1).trans
    ((raw_range P L one i x).2.trans (outside_bound P pair))

/-- The expected increment after centering is at most twice the
original expected increment. -/
lemma center_upper (hδ : 0 < δ) (rawLe : (raw P L one).variation x y ≤ 2 * dist x y) :
    (center P L one δ).variation x y ≤ δ * dist x y := by
  let A := raw P L one
  have mean : |A.mean x - A.mean y| ≤ 2 * dist x y := (A.mean_bound _ _).trans rawLe
  have row (i : A.Ω) :
      |(center P L one δ).f i x - (center P L one δ).f i y| ≤
        δ / 16 * (|A.f i x - A.f i y| + 2 * dist x y) := by
    change |δ/16 * (A.f i x - A.mean x) - δ/16 * (A.f i y - A.mean y)| ≤ _
    rw [← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < δ / 16),sub_sub_sub_comm]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add le_rfl mean)) (by positivity)
  rw [Draw.variation_eq]
  have e := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (row i) (A.pos i)
  refine e.trans ?_
  simp_rw [mul_left_comm (A.w _) (δ/16)]
  rw [← mul_sum]
  simp_rw [mul_add]
  rw [sum_add_distrib, ← sum_mul,A.total,one_mul,← A.variation_eq]
  change A.variation x y ≤ 2 * dist x y at rawLe
  linarith only [mul_le_mul_of_nonneg_left rawLe hδ.le,
    mul_nonneg hδ.le (dist_nonneg (x := x) (y := y))]

#print axioms raw_bound
#print axioms raw_step
#print axioms center_upper

/-- On an oriented steep edge no positive row reverses order. The
pointwise centering then gives equality of the expected cost and the
height difference, including when that difference is zero. -/
lemma steep_eq (u : V → ℝ) (hδ : 0 < δ)
    (rawLe : (raw P L one).variation x y ≤ 2 * dist x y)
    (drop : ∀ j, x ∈ P.cell j → y ∈ P.cell j → L.dropMass x y ≤ 0)
    (steep : δ * dist x y ≤ u y - u x) :
    (center P L one δ).spread x y (u x - u y) = |u x - u y| := by
  let A := raw P L one
  let Y := center P L one δ
  have nn := mul_nonneg hδ.le (dist_nonneg (x := x) (y := y))
  have step (i : Y.Ω) (hi : 0 < Y.w i) : Y.f i x - Y.f i y ≤ δ * dist x y := by
    change δ/16 * (A.f i x - A.mean x) - δ/16 * (A.f i y - A.mean y) ≤ _
    rw [← mul_sub,sub_sub_sub_comm]
    have mean := (abs_le.mp ((A.mean_bound _ _).trans rawLe)).1
    have bound : A.f i x - A.f i y ≤ dist x y := raw_step P L one drop i hi
    apply le_trans (b := δ/16 * (3 * dist x y))
    · exact mul_le_mul_of_nonneg_left (by linarith only [mean,bound]) (by positivity)
    linarith only [nn]
  change Y.spread x y _ = _
  calc
    _ = ∑ i, Y.w i * ((u y - u x) - (Y.f i x - Y.f i y)) := by
      apply sum_congr rfl
      intro i _
      rcases (Y.pos i).eq_or_lt with eq | hi
      · rw [← eq,zero_mul,zero_mul]
      rw [abs_of_nonpos (show u x - u y + (Y.f i x - Y.f i y) ≤ 0 by
        linarith only [step i hi,steep])]
      ring
    _ = _ := by
      simp_rw [mul_sub (Y.w _) (u y - u x),mul_sub (Y.w _) (Y.f _ x)]
      rw [sum_sub_distrib,sum_sub_distrib,← sum_mul,Y.total,one_mul]
      change u y - u x - (Y.mean x - Y.mean y) = _
      rw [show Y.mean x = 0 from centered P L one δ x,
        show Y.mean y = 0 from centered P L one δ y,sub_zero,sub_zero,
        abs_sub_comm,abs_of_nonneg (nn.trans steep)]

variable {H : SimpleGraph W} {f : W → V} {u : V → ℝ}

/-- Flatness on every restored edge, no matter which cells cover its
endpoints. In the small-increment case the absolute-error bound
suffices. In either steep direction the directed estimate is exact. -/
theorem flat (hδ : 0 < δ)
    (mark : ∀ j, Marked H f dist (P.cell j) (P.size j) β δ u L)
    (a b : W) (edge : H.Adj a b) :
    (center P L one δ).spread (f a) (f b) (u (f a) - u (f b)) ≤
      max |u (f a) - u (f b)| (2 * δ * dist (f a) (f b)) := by
  have bound (c d : W) : (raw P L one).variation (f c) (f d) ≤ 2 * dist (f c) (f d) :=
    raw_bound P L one fun j hc hd => (mark j c hc d hd).2.1
  have up (c d : W) (e : H.Adj c d) (high : δ * dist (f c) (f d) ≤ u (f d) - u (f c)) :
      (center P L one δ).spread (f c) (f d) (u (f c) - u (f d)) = |u (f c) - u (f d)| :=
    steep_eq P L one u hδ (bound c d) (fun j hc hd => (mark j c hc d hd).2.2 e high) high
  by_cases forward : δ * dist (f a) (f b) ≤ u (f b) - u (f a)
  · exact le_max_of_le_left (up a b edge forward).le
  by_cases backward : δ * dist (f b) (f a) ≤ u (f a) - u (f b)
  · apply le_max_of_le_left
    rw [abs_sub_comm,← up b a edge.symm backward]
    apply sum_le_sum
    intro i _
    rw [← neg_sub (u (f b)),← neg_sub ((center P L one δ).f i (f b)),← neg_add,abs_neg]
  rw [dist_comm] at backward
  let Y := center P L one δ
  have small : |u (f a) - u (f b)| ≤ δ * dist (f a) (f b) :=
    abs_le.mpr ⟨by linarith only [forward],le_of_not_ge backward⟩
  apply le_max_of_le_right
  apply le_trans (b := ∑ i, Y.w i * (δ * dist (f a) (f b) + |Y.f i (f a) - Y.f i (f b)|))
  · exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      ((abs_add_le _ _).trans (add_le_add small le_rfl)) (Y.pos i)
  simp_rw [mul_add (Y.w _)]
  rw [sum_add_distrib,← sum_mul,Y.total,one_mul,← Y.variation_eq]
  have e : Y.variation (f a) (f b) ≤ δ * dist (f a) (f b) :=
    center_upper P L one hδ (bound a b)
  linarith only [e]

#print axioms steep_eq
#print axioms flat

/-- Uniform gain conditional on the correct parity and padding. -/
def cellFactor (α β δ : ℝ) : ℝ :=
  3 * (δ/16) * α * Real.exp (-4) * β * δ / 8

lemma cellFactor_pos (ha : 0 < α) (hb : 0 < β) (hd : 0 < δ) :
    0 < cellFactor α β δ := by unfold cellFactor; positivity

/-- Whenever the bits differ, at least the smaller of the two weights
is detected before subtracting the mean. The mean can lose at most
two more copies of the distance. -/
lemma changed (hδ : 0 < δ) (hx : x ∈ P.cell j) (hy : y ∈ P.cell j)
    (heavy : α * P.size j ≤ P.weight y)
    (tiny : dist x y ≤ α * P.size j / 12)
    (cost : L.cost x y ≤ dist x y / P.size j)
    (i : L.Ω) (ne : L.bit i x ≠ L.bit i y) :
    δ/16 * (3 * α * P.size j / 4) ≤ |(center P L one δ).f i x - (center P L one δ).f i y| := by
  let A := raw P L one
  have both : α * P.size j - dist x y ≤ |A.f i x - A.f i y| := by
    have left := P.step y x
    rw [dist_comm] at left
    cases e : L.bit i x <;> cases e' : L.bit i y <;>
      simp [A,raw,e,e',abs_of_nonneg (P.nonneg x),abs_of_nonneg (P.nonneg y)] at ne ⊢
    all_goals linarith only [left,heavy,dist_nonneg (x := x) (y := y)]
  have mean := (A.mean_bound _ _).trans (raw_within P L one hx hy cost)
  change _ ≤ |δ/16 * (A.f i x - A.mean x) - δ/16 * (A.f i y - A.mean y)|
  rw [← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < δ / 16),sub_sub_sub_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have t := abs_sub_abs_le_abs_sub (A.f i x - A.f i y) (A.mean x - A.mean y)
  linarith only [t,both,mean,tiny]

/-- A pair covered by a padded cell gets its full lower bound from
the marked disagreement probability. The radius cancels exactly. -/
theorem cell_gain (hδ : 0 < δ) (ha : 0 < α)
    (mark : Marked H f dist (P.cell j) (P.size j) β δ u L) (a b : W)
    (hx : f a ∈ P.cell j) (hy : f b ∈ P.cell j)
    (heavy : α * P.size j ≤ P.weight (f b))
    (tiny : dist (f a) (f b) ≤ α * P.size j / 12) :
    cellFactor α β δ * dist (f a) (f b) ≤ (center P L one δ).variation (f a) (f b) := by
  obtain ⟨lower,upper,_⟩ := mark a hx b hy
  have hr := P.pos j
  let B := δ/16 * (3 * α * P.size j / 4)
  have eq : cellFactor α β δ * dist (f a) (f b) =
      Real.exp (-4) / (2 * P.size j) * (β * (δ * dist (f a) (f b))) * B := by
    unfold cellFactor B
    field_simp
    ring
  rw [eq,Draw.variation_eq]
  apply (mul_le_mul_of_nonneg_right lower (by unfold B; positivity : 0 ≤ B)).trans
  rw [Law.cost,sum_mul]
  apply sum_le_sum
  intro i _
  split
  · rw [zero_mul]
    exact mul_nonneg (L.pos _) (abs_nonneg _)
  · rename_i ne
    exact mul_le_mul_of_nonneg_left (changed P L one hδ hx hy heavy tiny upper i ne) (L.pos _)

#print axioms cellFactor_pos
#print axioms changed
#print axioms cell_gain
end GNRS.Assembly.Core
