import Proofs.Combinatorics.CliqueShortening
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Nat.Find

/-!
# One backward comparison for two cut laws on a path of bags

The index i represents one bag on a root-to-bag path, with A i its
incoming intersection. The two laws can supply the direct estimate in
different bags. They do not have to have the same trace as one another.
See Research/GNRSSingleCrossing.md, Section 5.
-/

noncomputable section
namespace GNRS.Runs
open GNRS.Assembly GNRS.Facial SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {d : V → V → ℝ}

/-- A witness pair in the interface keeps the scale alive. -/
def Active (d : V → V → ℝ) (S : Set V) (s : ℝ) : Prop :=
  ∃ u ∈ S, ∃ v ∈ S, s / 2 ≤ d u v ∧ d u v ≤ 4*s

/-- Every interface point is at least the indicated distance away.
This formulation includes the empty root interface. -/
def Away (d : V → V → ℝ) (S : Set V) (x : V) (r : ℝ) : Prop :=
  ∀ u ∈ S, r ≤ d x u

/-- Either the current input is inactive or the active suffix starts
just after an inactive input. Its start depends only on the geometry. -/
theorem suffix (A : ℕ → Set V) (root : A 0 = ∅) (s : ℝ) (n : ℕ)
    (last : Active d (A n) s) :
    ∃ j < n, ¬ Active d (A j) s ∧ ∀ i, j < i → i ≤ n → Active d (A i) s := by
  classical
  let good (k : ℕ) := k ≤ n ∧ ∀ i, k ≤ i → i ≤ n → Active d (A i) s
  have ex : ∃ k, good k := by
    refine ⟨n,le_rfl,?_⟩
    intro i lo hi
    rwa [le_antisymm hi lo]
  have yes := Nat.find_spec ex
  have zero : Nat.find ex ≠ 0 := by
    intro eq
    obtain ⟨x,hx,_⟩ := yes.2 0 eq.le (Nat.zero_le n)
    rw [root] at hx
    exact hx
  let j := Nat.find ex - 1
  have prev : j + 1 = Nat.find ex := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr zero)
  have before : j < Nat.find ex := prev.le
  have bound := lt_of_lt_of_le before yes.1
  refine ⟨j, bound, ?_, fun i hi h => yes.2 i (prev.ge.trans hi) h⟩
  intro atJ
  apply Nat.find_min ex before
  refine ⟨bound.le, ?_⟩
  intro i lo hi
  rcases lo.eq_or_lt with eq | lt
  · rwa [← eq]
  exact yes.2 i (prev.ge.trans lt) hi

/-- Moving both ends to nearby representatives changes distance by at
most the sum of the two movements. -/
private lemma move (geo : Geodesic G d) (x y u v : V) :
    d x y ≤ d x u + d u v + d y v ∧ d u v ≤ d x u + d x y + d y v := by
  constructor <;> linarith only [geo.tri x u v, geo.tri x v y, geo.tri u x y,
    geo.tri u y v, geo.sym u x, geo.sym y v]

/-- The slack in the activity window covers both the original scale
and the wider range produced after moving to representatives. -/
theorem inactive (geo : Geodesic G d) (S : Set V) (s : ℝ) (x y : V)
    (off : ¬ Active d S s) (lo : 3*s/4 ≤ d x y) (hi : d x y ≤ 9*s/4) :
    Away d S x (d x y/16) ∨ Away d S y (d x y/16) := by
  by_contra bad
  unfold Away at bad
  push Not at bad
  obtain ⟨⟨u,hu,nearX⟩,⟨v,hv,nearY⟩⟩ := bad
  have pair := move geo x y u v
  exact off ⟨u,hu,v,hv, by linarith only [lo,hi,nearX,nearY,pair.1],
    by linarith only [hi,lo,nearX,nearY,pair.2]⟩

/-- One bound on every common-bag pair, uniform in path length.
R and P are the two global laws, L bounds their sum from above,
g is the direct lower factor away from the input and b is the
frozen scale contribution per unit scale. No hypothesis asks for
lower bounds for pairs close to both ends of the input. -/
theorem common_pair (geo : Geodesic G d) (A B : ℕ → Set V) (n : ℕ)
    (root : A 0 = ∅) (inside : ∀ j < n, A (j+1) ⊆ B j)
    (R P : Law V) (L g b ε : ℝ)
    (hL : 0 ≤ L) (hg : 0 ≤ g) (hb : 0 ≤ b)
    (tiny : ε ≤ 1/8) (margin : 8*L*ε ≤ g)
    (upper : ∀ x y, (R.plus P).cost x y ≤ L * d x y)
    (direct : ∀ i ≤ n, ∀ x ∈ B i, ∀ y ∈ B i,
      (Away d (A i) x (d x y / 16) ∨ Away d (A i) y (d x y / 16)) →
      g * d x y ≤ (R.plus P).cost x y)
    (frozen : ∀ z : ℤ, ∀ j < n, ¬ Active d (A j) (2^z) →
      (∀ i, j < i → i ≤ n → Active d (A i) (2^z)) →
      ∀ x ∈ B n, ∀ y ∈ B n, 2^z ≤ d x y → d x y < 2*(2^z) →
      (Away d (A (j+1)) x (ε*2^z) ∨ Away d (A (j+1)) y (ε*2^z)) →
      b * (2^z) ≤ P.cost x y)
    (x : V) (hx : x ∈ B n) (y : V) (hy : y ∈ B n) :
    min (g/4) (b/2) * d x y ≤ (R.plus P).cost x y := by
  by_cases eq : x = y
  · rw [eq, geo.diag, mul_zero, Law.cost_self]
  obtain ⟨z,lo,high⟩ := exists_mem_Ico_zpow (geo.pos eq) (show (1:ℝ) < 2 by norm_num)
  let s := (2:ℝ)^z
  have pos : 0 < s := zpow_pos (by norm_num : (0:ℝ) < 2) z
  have hi : d x y < 2*s := by simpa only [zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),
    zpow_one, s, mul_comm] using high
  have byG := mul_le_mul_of_nonneg_right (min_le_left (g/4) (b/2)) (geo.nonneg x y)
  by_cases onScale : Active d (A n) s
  · obtain ⟨j,earlier,off,run⟩ := suffix A root s n onScale
    by_cases far : Away d (A (j+1)) x (ε*s) ∨ Away d (A (j+1)) y (ε*s)
    · have gain := frozen z j earlier off run x hx y hy lo hi far
      have byB := mul_le_mul_of_nonneg_right (min_le_right (g/4) (b/2)) (geo.nonneg x y)
      rw [Law.plus_cost]
      exact byB.trans (le_add_of_nonneg_of_le (R.nonneg x y) (by
        change b*s ≤ P.cost x y at gain
        linarith only [gain,mul_le_mul_of_nonneg_left hi.le hb]))
    -- No induction on j. Go back to the previous bag once, and pay
    -- for the two movements using only the global upper estimate.
    unfold Away at far
    push Not at far
    obtain ⟨⟨u,hu,nearX⟩,⟨v,hv,nearY⟩⟩ := far
    have pair := move geo x y u v
    have fee := mul_le_mul_of_nonneg_right tiny pos.le
    change s ≤ d x y at lo
    have range := inactive geo (A j) s u v off
      (by linarith only [nearX,nearY,lo,fee,pair.1])
      (by linarith only [nearX,nearY,hi,fee,pair.2])
    have pay := direct j earlier.le u (inside j earlier hu) v (inside j earlier hv) range
    have comp : 3*s/4 ≤ d u v := by linarith only [nearX,nearY,lo,fee,pair.1]
    apply byG.trans
    let F := R.plus P
    have via : F.cost u v ≤ L * d x u + F.cost x y + L * d y v := by
      have first : F.cost u x ≤ L * d x u := by rw [F.symm]; exact upper x u
      exact (F.triangle u y v).trans (add_le_add
        ((F.triangle u x y).trans (add_le_add_left first _)) (upper y v))
    change g * d u v ≤ F.cost u v at pay
    change g/4 * d x y ≤ F.cost x y
    linarith only [pay,via,mul_le_mul_of_nonneg_left comp hg,
      mul_le_mul_of_nonneg_left hi.le hg, mul_le_mul_of_nonneg_right margin pos.le,
      mul_le_mul_of_nonneg_left nearX.le hL, mul_le_mul_of_nonneg_left nearY.le hL]
  · change s ≤ d x y at lo
    have far := inactive geo (A n) s x y onScale
      (by linarith only [pos,lo]) (by linarith only [pos,hi])
    apply byG.trans
    linarith only [direct n le_rfl x hx y hy far, mul_nonneg hg (geo.nonneg x y)]

end GNRS.Runs

#print axioms GNRS.Runs.suffix
#print axioms GNRS.Runs.inactive
#print axioms GNRS.Runs.common_pair
