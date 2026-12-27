import Proofs.Combinatorics.GNRSExtendCorrect

/-!
# Inputs and targets for directed extension

The bounded-treewidth statement `thm:width` in
`Papers/gnrs-article.tex` supplies a cut law with a common-ball
variation bound and an order threshold. Both properties descend
to terminal subsets. The ambient target for `lem:extend` and
`lem:loc` keeps the height and upper bound everywhere, with its
lower bound required only for pairs of terminals.
-/

noncomputable section
open scoped Classical
namespace GNRS.Extend
open SimpleGraph Problem Assembly

variable {V : Type*}

/-- The conclusion of directed extension, including nonexpansion
at pairs with no terminal endpoint. -/
def Ambient (d : V → V → ℝ) (Z : Set V) (h : V → ℝ) (c : ℝ) : Prop :=
  ∃ L : Law V, (∀ x y, L.oneMass x - L.oneMass y = h x - h y) ∧
    (∀ x y, L.cost x y ≤ d x y) ∧ ∀ x ∈ Z, ∀ y ∈ Z, c * d x y ≤ L.cost x y

/-- All rows changing anywhere in the same closed ball are counted
once. Comparing every point with the center detects nonconstancy. -/
def Variation (L : Law V) (d : V → V → ℝ) (U : ℝ) : Prop :=
  ∀ x, ∀ r : ℝ, 0 ≤ r →
    (∑ i, if ∃ y, d x y ≤ r ∧ L.bit i x ≠ L.bit i y then L.w i else 0) ≤ U * r

/-- The three properties of the terminal law used by the extension
argument. Only positive rows need to respect the order threshold. -/
structure Ordered (L : Law V) (d : V → V → ℝ) (h : V → ℝ) (a c U : ℝ) : Prop where
  lower : ∀ x y, c * d x y ≤ L.cost x y
  varying : Variation L d U
  rising : ∀ i, 0 < L.w i → ∀ x y, a * d x y ≤ h y - h x →
    L.bit i x = true → L.bit i y = true

/-- Full conclusion of `thm:width` at one fixed weighting and
contraction. Both constants are uniform over all pairs and balls. -/
def WidthLaw (d : V → V → ℝ) (h : V → ℝ) (a c U : ℝ) : Prop :=
  ∃ L : Law V, (∀ x y, L.oneMass x - L.oneMass y = h x - h y) ∧
    (∀ x y, L.cost x y ≤ U * d x y) ∧ Ordered L d h a c U

/-- Uniformity over lengths and heights on a given graph. -/
def Width (G : SimpleGraph V) (a c U : ℝ) : Prop :=
  G.Connected ∧ ∀ l, Lengths G l → ∀ h : V → ℝ,
    (∀ x y, |h x - h y| ≤ distance G l x y) → WidthLaw (distance G l) h a c U

#print axioms Ambient
#print axioms Variation
#print axioms Ordered
#print axioms WidthLaw
#print axioms Width

end GNRS.Extend
