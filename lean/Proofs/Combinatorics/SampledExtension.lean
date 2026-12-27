import Proofs.Combinatorics.CliqueAssembly
import Mathlib.Data.Fintype.Sigma

/-!
# Transferring local cut witnesses through random maps

The finite transfer below needs only bounds on expected image distances.
Research/GNRSLocal.md constructs maps satisfying a stronger estimate for
bounded-aspect-ratio metrics excluding a fixed minor.
-/

noncomputable section
namespace GNRS.Sampling
open GNRS.Assembly

variable {V : Type*} {I : Type} [Fintype I] {T : Type*}

/-- A terminal split is recorded up to complementation. Equality of the
pairwise disagreement relations handles both orientations at once. -/
def sameSplit (b c : T → Bool) : Prop :=
  ∀ u v, (b u = b v ↔ c u = c v)

/-- Mass of a specified terminal split in a finite cut law. We require a
common mass only for nonconstant patterns in the transfer theorem. -/
def splitMass (L : Law V) (mark : T → V) (pattern : T → Bool) : ℝ := by
  classical
  exact ∑ j, if sameSplit (L.bit j ∘ mark) pattern then L.w j else 0

/-- Draw a map index, then take a row of that image's cut law. The row
types can be different at each index. Image laws are stored on V and
only their restrictions to the corresponding ranges will be used. -/
def mixture (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (f : I → V → V) (L : I → Law V) :
    Law V where
  Ω := Σ i, (L i).Ω
  finite := inferInstance
  w z := p z.1 * (L z.1).w z.2
  pos z := mul_nonneg (hp z.1) ((L z.1).pos z.2)
  bit z := (L z.1).bit z.2 ∘ f z.1

/-- Costs average exactly, including for zero-probability indices. -/
theorem cost_mixture (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (f : I → V → V)
    (L : I → Law V) (x y : V) :
    (mixture p hp f L).cost x y = ∑ i, p i * (L i).cost (f i x) (f i y) := by
  simp only [Law.cost, mixture, Function.comp_apply, Finset.mul_sum,
    mul_ite, mul_zero]
  erw [Fintype.sum_sigma]
  rfl

/-- Fixing the marked vertices retains the exact weight of every
prescribed split. This applies even when there are more than three
terminals, for which preserving all pair distances would be insufficient. -/
theorem split_mixture (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (one : ∑ i, p i = 1)
    (f : I → V → V) (L : I → Law V) (mark : T → V)
    (fix : ∀ i t, f i (mark t) = mark t) (pattern : T → Bool)
    (w : ℝ) (same : ∀ i, splitMass (L i) mark pattern = w) :
    splitMass (mixture p hp f L) mark pattern = w := by
  classical
  have pull (i : I) (j : (L i).Ω) :
      ((L i).bit j ∘ f i) ∘ mark = (L i).bit j ∘ mark := by
    funext t
    simp [fix]
  calc
    _ = ∑ i, p i * splitMass (L i) mark pattern := by
      simp only [splitMass, mixture, pull, Finset.mul_sum,
        mul_ite, mul_zero]
      erw [Fintype.sum_sigma]
    _ = w := by simp only [same, ← Finset.sum_mul, one, one_mul]

/-- The local hypotheses are only imposed on subsets of size at most m
containing the marked points. The parameter err represents the permitted
multiplicative error in the expected image metric. -/
theorem transfer (d : V → V → ℝ) (mark : T → V) (trace : (T → Bool) → ℝ)
    (a b err : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (m : ℕ)
    (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (one : ∑ i, p i = 1)
    (f : I → V → V) (fix : ∀ i t, f i (mark t) = mark t)
    (small : ∀ i, ∃ S : Finset V, S.card ≤ m ∧ ∀ x, f i x ∈ S)
    (approx : ∀ x y, (1 - err) * d x y ≤ ∑ i, p i * d (f i x) (f i y) ∧
      (∑ i, p i * d (f i x) (f i y)) ≤ (1 + err) * d x y)
    (witness : ∀ S : Finset V, S.card ≤ m → (∀ t, mark t ∈ S) →
      ∃ L : Law V, (∀ c : T → Bool, (∃ u v, c u ≠ c v) → splitMass L mark c = trace c) ∧
        ∀ x ∈ S, ∀ y ∈ S, a * d x y ≤ L.cost x y ∧ L.cost x y ≤ b * d x y) :
    ∃ L : Law V, (∀ c : T → Bool, (∃ u v, c u ≠ c v) → splitMass L mark c = trace c) ∧
      ∀ x y, a * ((1 - err) * d x y) ≤ L.cost x y ∧ L.cost x y ≤ b * ((1 + err) * d x y) := by
  classical
  choose S size mem using small
  have contains (i : I) (t : T) : mark t ∈ S i := by
    simpa only [fix] using mem i (mark t)
  choose L hL bounds using fun i => witness (S i) (size i) (contains i)
  refine ⟨mixture p hp f L, ?_, ?_⟩
  · exact fun c hc => split_mixture p hp one f L mark fix c _ (fun i => hL i c hc)
  intro x y
  rw [cost_mixture]
  have pair (i : I) := bounds i _ (mem i x) _ (mem i y)
  constructor
  · apply le_trans (mul_le_mul_of_nonneg_left (approx x y).1 ha)
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      rw [mul_left_comm a]
      exact mul_le_mul_of_nonneg_left (pair i).1 (hp i)
  · apply le_trans _ (mul_le_mul_of_nonneg_left (approx x y).2 hb)
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      rw [mul_left_comm b]
      exact mul_le_mul_of_nonneg_left (pair i).2 (hp i)

end GNRS.Sampling

#print axioms GNRS.Sampling.cost_mixture
#print axioms GNRS.Sampling.split_mixture
#print axioms GNRS.Sampling.transfer
