import Proofs.Combinatorics.GNRSExtendData
import Mathlib.Data.Set.Finite.Lemmas

/-!
# The two directed distances attached to a terminal row

For `lem:extend` of `Papers/gnrs-article.tex`, measure the distance
*from* an active terminal and *to* an inactive one, adding the height
difference in the direction of travel. The order threshold keeps the
sum strictly positive. The minimizing terminals may vary with the row
and the ambient vertex.
-/

noncomputable section
namespace GNRS.Extend

variable {V : Type*} [MetricSpace V] {Z : Set V} {h : V → ℝ}

/-- The slack for a directed height increment. -/
def slack (h : V → ℝ) (x y : V) : ℝ := dist x y + h x - h y

lemma slack_bounds (hh : ∀ x y, |h x - h y| ≤ dist x y) (x y : V) :
    0 ≤ slack h x y ∧ slack h x y ≤ 2 * dist x y := by
  obtain ⟨ha, hb⟩ := abs_le.mp (hh x y)
  unfold slack
  constructor <;> linarith only [ha, hb]

lemma slack_triangle (h : V → ℝ) (x y z : V) :
    slack h x z ≤ slack h x y + slack h y z := by
  unfold slack
  linarith only [dist_triangle x y z]

/-- A nonconstant row satisfying the order hypothesis on terminals. -/
structure Row (Z : Set V) (h : V → ℝ) where
  bit : Z → Bool
  lip : ∀ x y, |h x - h y| ≤ dist x y
  active : ∃ i, bit i = true
  inactive : ∃ j, bit j = false
  gap : ∀ i j, bit i = true → bit j = false →
    h j - h i < dist (i : V) (j : V) / 4

namespace Row

variable [Finite V] (P : Row Z h)

/-- A minimizing active terminal exists, since the set is finite. -/
lemma incoming (x : V) :
    ∃ i : Z, P.bit i = true ∧ ∀ k, P.bit k = true → slack h i x ≤ slack h k x :=
  Set.exists_min_image {i | P.bit i = true} (fun i : Z => slack h i x)
    (Set.toFinite _) P.active

/-- The other minimum uses the reverse direction. -/
lemma outgoing (x : V) :
    ∃ j : Z, P.bit j = false ∧ ∀ k, P.bit k = false → slack h x j ≤ slack h x k :=
  Set.exists_min_image {j | P.bit j = false} (fun j : Z => slack h x j)
    (Set.toFinite _) P.inactive

def i (x : V) : Z := (P.incoming x).choose
def j (x : V) : Z := (P.outgoing x).choose
def a (x : V) : ℝ := slack h (P.i x) x
def b (x : V) : ℝ := slack h x (P.j x)
def total (x : V) : ℝ := P.a x + P.b x

lemma i_active (x : V) : P.bit (P.i x) = true := (P.incoming x).choose_spec.1
lemma j_inactive (x : V) : P.bit (P.j x) = false := (P.outgoing x).choose_spec.1
lemma a_min (x : V) (k : Z) (hk : P.bit k = true) : P.a x ≤ slack h k x :=
  (P.incoming x).choose_spec.2 k hk
lemma b_min (x : V) (k : Z) (hk : P.bit k = false) : P.b x ≤ slack h x k :=
  (P.outgoing x).choose_spec.2 k hk

lemma a_nonneg (x : V) : 0 ≤ P.a x := (slack_bounds P.lip _ _).1
lemma b_nonneg (x : V) : 0 ≤ P.b x := (slack_bounds P.lip _ _).1

/-- Both of the one-sided changes are bounded by the same slack. -/
lemma steps (x y : V) :
    P.a y - P.a x ≤ slack h x y ∧ P.b x - P.b y ≤ slack h x y := by
  have h₁ := (P.a_min y _ (P.i_active x)).trans (slack_triangle h (P.i x) x y)
  have h₂ := (P.b_min x _ (P.j_inactive y)).trans (slack_triangle h x y (P.j y))
  unfold a at h₁
  unfold b at h₂
  unfold a b
  constructor <;> linarith only [h₁, h₂]

/-- In particular, each individual minimizing terminal lies within
four thirds of the sum of the two directed distances. -/
lemma far (x : V) :
    3 * (dist x (P.i x) + dist x (P.j x)) < 4 * P.total x := by
  have hgap := P.gap _ _ (P.i_active x) (P.j_inactive x)
  have ht := dist_triangle (P.i x : V) x (P.j x)
  unfold total a b slack
  rw [dist_comm x (P.i x)]
  linarith only [hgap, ht]

lemma pos (x : V) : 0 < P.total x := by
  have hf := P.far x
  have hd := add_nonneg (dist_nonneg (x := x) (y := (P.i x : V)))
    (dist_nonneg (x := x) (y := (P.j x : V)))
  linarith only [hf, hd]

/-- The two inequalities for the minimizing terminals are used with
different choices of row at different points of the proof. -/
lemma near (x : V) :
    3 * dist x (P.i x) < 4 * P.total x ∧ 3 * dist x (P.j x) < 4 * P.total x := by
  have h₁ := dist_nonneg (x := x) (y := (P.i x : V))
  have h₂ := dist_nonneg (x := x) (y := (P.j x : V))
  constructor <;> linarith only [P.far x, h₁, h₂]

#print axioms slack_bounds
#print axioms slack_triangle
#print axioms incoming
#print axioms outgoing
#print axioms i_active
#print axioms j_inactive
#print axioms a_min
#print axioms b_min
#print axioms a_nonneg
#print axioms b_nonneg
#print axioms steps
#print axioms far
#print axioms pos
#print axioms near

end Row
end GNRS.Extend
