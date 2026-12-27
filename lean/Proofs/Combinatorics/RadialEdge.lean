import Proofs.Combinatorics.CutOperations

/-!
# Passing an oriented height through an edge

The auxiliary potential is a truncated distance for a directed metric.
One quarter of the old length remains available on every ordinary edge.
The inherited edge is handled separately. See Research/GNRSRadial.md
for the passage from these finite calculations to a tree of pieces.
-/

noncomputable section
namespace GNRS.RadialEdge

open GNRS.Assembly
variable {V : Type*}

/-- Unsymmetrized mass of rows active at the vertex. A common shift of
these masses has no effect on their differences or on cut distances. -/
def level (L : Law V) (x : V) : ℝ := ∑ i, if L.bit i x then L.w i else 0

/-- Orientation away from a point turns its cut distances into heights. -/
theorem level_orient (L : Law V) (o x : V) : level (L.orient o) x = L.cost o x := by
  unfold level Law.cost
  refine Finset.sum_congr rfl fun i _ => ?_
  change (if L.bit i o ^^ L.bit i x then L.w i else 0) = _
  cases ho : L.bit i o <;> cases hx : L.bit i x <;> simp

/-- Disjoint collections of cuts contribute additively to the height. -/
theorem level_plus (L M : Law V) (x : V) :
    level (L.plus M) x = level L x + level M x := by
  change (∑ i : L.Ω ⊕ M.Ω, if Sum.elim L.bit M.bit i x then Sum.elim L.w M.w i else 0) = _
  rw [Fintype.sum_sum_type]
  rfl

/-- The directed distance from b to x is d(b,x)+h(x)-h(b).
Truncating its quarter gives the part to subtract from the height. -/
def bump (d : V → V → ℝ) (h : V → ℝ) (b : V) (r : ℝ) (x : V) : ℝ :=
  max 0 (r - (d b x + h x - h b) / 4)

/-- The price allowed at an outgoing edge depends on its original
length and its prescribed height change. -/
def cap (D H : ℝ) : ℝ := (D + |H|) / 2

/-- The one-sided estimate uses just the triangle through x and the
Lipschitz bound. It works for arbitrary heights, even with no root. -/
theorem directed (d : V → V → ℝ) (h : V → ℝ) (b : V) (r : ℝ)
    (x y : V) (tri : d b y ≤ d b x + d x y) (lip : h x - h y ≤ d x y) :
    4 * (bump d h b r x - bump d h b r y) ≤ d x y - (h x - h y) := by
  unfold bump
  rcases le_total 0 (r - (d b x + h x - h b) / 4) with active | idle
  · rw [max_eq_right active]
    linarith only [tri, le_max_right 0 (r - (d b y + h y - h b) / 4)]
  · rw [max_eq_left idle]
    linarith only [lip, le_max_left 0 (r - (d b y + h y - h b) / 4)]

/-- The two bounds on the change P of the bump leave enough for the
new height change H+P and a uniform lower bound. On a saturated
ascent both pieces must share its orientation exactly. -/
theorem budget (D H P : ℝ) (lo : -D ≤ H) (hi : H ≤ D)
    (forward : 4*P ≤ D-H) (backward : -4*P ≤ D+H) :
    D/4 ≤ cap D H - |P| ∧ |H+P| ≤ cap D H - |P| ∧
    (H = D → H+P = cap D H - |P|) := by
  unfold cap
  rw [abs_le]
  have a := le_abs_self H
  have b := neg_le_abs H
  rcases le_total 0 P with pos | neg
  · rw [abs_of_nonneg pos]
    refine ⟨by linarith, ⟨by linarith, by linarith⟩, ?_⟩
    intro eq
    rw [abs_of_nonneg (show 0 ≤ H by linarith)]
    linarith
  · rw [abs_of_nonpos neg]
    refine ⟨by linarith, ⟨by linarith, by linarith⟩, ?_⟩
    intro eq
    rw [abs_of_nonneg (show 0 ≤ H by linarith)]
    linarith

/-- Both endpoints have the intended bump values when the inherited
cost t lies between the height difference and the old edge cap. -/
theorem tips (d : V → V → ℝ) (h : V → ℝ) (a b : V) (t : ℝ)
    (self : d b b = 0) (order : h a ≤ h b) (low : h b - h a ≤ t)
    (high : t ≤ cap (d b a) (h b - h a)) :
    let r := (t - (h b - h a))/2
    bump d h b r a = 0 ∧ bump d h b r b = r := by
  unfold cap at high
  rw [abs_of_nonneg (sub_nonneg.mpr order)] at high
  dsimp only [bump]
  constructor
  · exact max_eq_left (by linarith)
  · rw [self, zero_add, sub_self, zero_div, sub_zero]
    exact max_eq_right (by linarith)

/-- If h on the bag is the minimum of the two heights reached via a
and b, the bump simplifies to a truncated ordinary distance. -/
theorem root_formula (d : V → V → ℝ) (h : V → ℝ) (a b x : V) (r : ℝ)
    (space : h b - h a + 4*r ≤ d a b)
    (tri : d a b ≤ d a x + d b x)
    (via : h x = min (h a + d a x) (h b + d b x)) :
    bump d h b r x = max 0 (r - d b x/2) := by
  unfold bump
  rcases le_total (h a + d a x) (h b + d b x) with left | right
  · rw [min_eq_left left] at via
    rw [max_eq_left (show r - (d b x + h x - h b) / 4 ≤ 0 by linarith),
      max_eq_left (show r - d b x/2 ≤ 0 by linarith)]
  · rw [min_eq_right right] at via
    congr 1
    linarith

/-- Add the scalar -p to a law for height h+p. This cancels p in
the signed differences while keeping its absolute change as cost.
The input distance and the lower bound follow for the same law. -/
theorem combine [Finite V] (L : Law V) (h p : V → ℝ) (a b : V) (t : ℝ)
    (height : ∀ x y, level L x - level L y = (h x + p x) - (h y + p y))
    (peaks : ∀ x, p x ≤ p b) (pa : p a = 0)
    (input : L.cost a b = t - p b) :
    ∃ R : Law V, R.cost a b = t ∧
      (∀ x y, level R x - level R y = h x - h y) ∧
      (∀ x y, R.cost x y = L.cost x y + |p x - p y|) ∧
      (∀ x y, L.cost x y ≤ R.cost x y) := by
  obtain ⟨S, distances⟩ := Law.scalar p
  have active (x : V) : level (S.orient b) x = p b - p x := by
    rw [level_orient, distances, abs_of_nonneg (sub_nonneg.mpr (peaks x))]
  refine ⟨L.plus (S.orient b), ?_, ?_, ?_, ?_⟩
  · rw [Law.plus_cost, Law.orient_cost, distances, abs_of_nonpos (sub_nonpos.mpr (peaks a)),
      input, pa]
    ring
  · intro x y
    rw [level_plus, level_plus, active, active]
    linarith only [height x y]
  · intro x y
    rw [Law.plus_cost, Law.orient_cost, distances]
  · intro x y
    rw [Law.plus_cost]
    exact le_add_of_nonneg_right (Law.nonneg _ _ _)

/-- The average of the two signed scalar sweeps is nonexpanding and
pays at least the normalized perturbation, with no loss in height. -/
theorem signed_sweeps (H F D : ℝ) (height : |H| ≤ D) (noise : |F| ≤ D) :
    (|H+F| + |H-F|)/2 = max |H| |F| ∧ max |H| |F| ≤ D := by
  refine ⟨?_, max_le height noise⟩
  simp only [abs_eq_max_neg, max_def]
  split_ifs <;> linarith

end GNRS.RadialEdge

#print axioms GNRS.RadialEdge.level_orient
#print axioms GNRS.RadialEdge.level_plus
#print axioms GNRS.RadialEdge.directed
#print axioms GNRS.RadialEdge.budget
#print axioms GNRS.RadialEdge.tips
#print axioms GNRS.RadialEdge.root_formula
#print axioms GNRS.RadialEdge.combine
#print axioms GNRS.RadialEdge.signed_sweeps
