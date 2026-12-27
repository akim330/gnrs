import Proofs.Combinatorics.GNRSExtendRow

/-!
# Clipping a terminal row to a function on the whole space

The fractions in `lem:extend` agree with the binary terminal data.
A vertex with a nearby terminal can change value only if a terminal of
the opposite bit lies in a controlled ball. Comparing two fractions
involves both denominators, so either can supply the required scale.
-/

noncomputable section
namespace GNRS.Extend.Row

variable {V : Type*} [MetricSpace V] [Finite V] {Z : Set V} {h : V → ℝ}
  (P : Row Z h) {x y : V}

/-- The unclipped ratio separates an inactive terminal from an active one. -/
def raw (x : V) : ℝ := 2 * P.b x / P.total x - 1 / 2

/-- Clip to the interval of admissible sweep fractions. -/
def g (x : V) : ℝ := min 1 (max 0 (P.raw x))

lemma range (x : V) : 0 ≤ P.g x ∧ P.g x ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

lemma below (hg : P.g x < 1) : P.raw x ≤ P.g x := by
  have hlt := (min_lt_iff.mp hg).resolve_left (lt_irrefl _)
  rw [g, min_eq_right hlt.le]
  exact le_max_right _ _

lemma above (hg : 0 < P.g x) : P.g x ≤ P.raw x := by
  have hlt := (lt_max_iff.mp (lt_min_iff.mp hg).2).resolve_left (lt_irrefl _)
  rw [g, max_eq_right hlt.le]
  exact min_le_right _ _

lemma b_lt (hg : P.g x < 1) : P.b x < 3 * P.a x := by
  have h₁ := (P.below hg).trans_lt hg
  have h₂ := (div_lt_iff₀ (P.pos x)).mp (sub_lt_iff_lt_add.mp h₁)
  unfold total at h₂
  linarith only [h₂]

lemma a_lt (hg : 0 < P.g x) : P.a x < 3 * P.b x := by
  have h₁ := hg.trans_le (P.above hg)
  have h₂ := (lt_div_iff₀ (P.pos x)).mp (lt_sub_iff_add_lt.mp h₁)
  unfold total at h₂
  linarith only [h₂]

/-- At a terminal the incoming or outgoing distance vanishes. -/
lemma terminal (z : Z) : P.g z = if P.bit z then 1 else 0 := by
  cases hb : P.bit z
  · suffices P.g z = 0 by simpa
    apply le_antisymm _ (P.range z).1
    by_contra! hg
    have h₁ := P.b_min z z hb
    simp only [slack, dist_self, zero_add, sub_self] at h₁
    linarith only [P.a_lt hg, h₁, P.a_nonneg z]
  · suffices P.g z = 1 by simpa
    apply le_antisymm (P.range z).2
    by_contra! hg
    have h₁ := P.a_min z z hb
    simp only [slack, dist_self, zero_add, sub_self] at h₁
    linarith only [P.b_lt hg, h₁, P.b_nonneg z]

/-- If the row is constant on the radius-`16R` ball of `z`, it has
that same value at any point within `2R` of `z` and within `R` of
some terminal `p`. Only the latter needs to depend on the point. -/
lemma constant {R : ℝ} (z p : Z) (hz : dist (z : V) x ≤ 2 * R) (hp : dist x p ≤ R)
    (flat : ∀ u : Z, dist (z : V) u ≤ 16 * R → P.bit z = P.bit u) :
    P.g x = if P.bit z then 1 else 0 := by
  have hr := dist_nonneg.trans hp
  have he := flat p (by linarith only [dist_triangle (z : V) x p, hz, hp, hr])
  split
  · rename_i hb
    apply le_antisymm (P.range _).2
    by_contra! hg
    have h₁ := (P.a_min x p (he.symm.trans hb)).trans (slack_bounds P.lip _ _).2
    rw [dist_comm] at h₁
    have h₂ := (P.near x).2
    unfold total at h₂
    have h₃ := flat (P.j x) (by
      linarith only [dist_triangle (z : V) x (P.j x), h₁, h₂, P.b_lt hg, hp, hz, hr])
    simp only [P.j_inactive, hb, Bool.true_eq_false] at h₃
  · rename_i hb
    apply le_antisymm _ (P.range _).1
    by_contra! hg
    have h₁ := (P.b_min x p (he.symm.trans (Bool.eq_false_iff.mpr hb))).trans
      (slack_bounds P.lip _ _).2
    have h₂ := (P.near x).1
    unfold total at h₂
    have h₃ := flat (P.i x) (by
      linarith only [dist_triangle (z : V) x (P.i x), h₁, h₂, P.a_lt hg, hp, hz, hr])
    exact hb (h₃.trans (P.i_active _))

/-- Expand the same numerator using each of the two denominators. -/
lemma cross (x y : V) :
    P.b x * P.total y - P.b y * P.total x ≤ slack h x y * P.total x ∧
    P.b x * P.total y - P.b y * P.total x ≤ slack h x y * P.total y := by
  obtain ⟨ha, hb⟩ := P.steps x y
  unfold total
  constructor
  · linarith only [mul_le_mul_of_nonneg_left ha (P.b_nonneg x),
      mul_le_mul_of_nonneg_left hb (P.a_nonneg x)]
  · linarith only [mul_le_mul_of_nonneg_left ha (P.b_nonneg y),
      mul_le_mul_of_nonneg_left hb (P.a_nonneg y)]

/-- A positive drop after clipping can only decrease the preexisting
drop. Clearing both denominators lets us cancel either factor. -/
lemma loss (hg : P.g y < P.g x) :
    (P.g x - P.g y) * P.total x ≤ 2 * slack h x y ∧
    (P.g x - P.g y) * P.total y ≤ 2 * slack h x y := by
  have h₁ := P.above ((P.range _).1.trans_lt hg)
  have h₂ := P.below (hg.trans_le (P.range _).2)
  unfold raw at h₁ h₂
  have h₃ := (le_div_iff₀ (P.pos x)).mp (le_sub_iff_add_le.mp h₁)
  have h₄ := (div_le_iff₀ (P.pos y)).mp (sub_le_iff_le_add.mp h₂)
  have h₅ := mul_le_mul_of_nonneg_right h₃ (P.pos y).le
  have h₆ := mul_le_mul_of_nonneg_right h₄ (P.pos x).le
  obtain ⟨hx, hy⟩ := P.cross x y
  constructor
  · apply (mul_le_mul_iff_left₀ (P.pos y)).mp
    linarith only [h₅, h₆, hy]
  · apply (mul_le_mul_iff_left₀ (P.pos x)).mp
    linarith only [h₅, h₆, hx]

#print axioms range
#print axioms below
#print axioms above
#print axioms b_lt
#print axioms a_lt
#print axioms terminal
#print axioms constant
#print axioms cross
#print axioms loss

end GNRS.Extend.Row
