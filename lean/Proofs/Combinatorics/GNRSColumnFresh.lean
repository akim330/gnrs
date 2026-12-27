import Proofs.Combinatorics.GNRSColumnAncestors
import Proofs.Combinatorics.GNRSColumnSeparationNoise
import Mathlib.Order.Interval.Finset.Nat

/-!
# Finite grid stability of the recursive interpolation formulas

The random choices in a chain can be part of a larger finite product.
A slot injection is needed only up to the final depth. Base values may
use all earlier noises, including those of very distant ancestors.
For distinct names, changing the later slot leaves both base values
and the other slot fixed. This proves the required fresh-coordinate
estimate directly for the recursive formulas.
-/

noncomputable section
open scoped Classical
namespace GNRS.Column.Interpolation
open Separation
variable {X I : Type*} [PseudoMetricSpace X] {A : Data X} {n m M : ℕ}

/-- An injection of the used prefix into an arbitrary noise table.
The other coordinates can be shared with other chains. -/
structure Grid (A : Data X) (I : Type*) (m n : ℕ) where
  portal : ℕ → Bool → X
  slot : Name → I
  distinct : ∀ d e, d.1 ≤ n → e.1 ≤ n → slot d = slot e → d = e
  step : ℝ
  pos : 0 < step
  width : step * m = A.q

namespace Grid
variable (G : Grid A I m n)

/-- Each slot uses the grid endpoints q and 2q. -/
def nodes (a : Noises I m) (j : ℕ) : A.Node where
  k := G.portal j
  α i t := A.q + G.step * (a (G.slot (j,i,t))).val
  range i t := by
    have bound : ((a (G.slot (j,i,t))).val : ℝ) ≤ m := by
      exact_mod_cast Nat.le_of_lt_succ (a (G.slot (j,i,t))).isLt
    have h := mul_le_mul_of_nonneg_left bound G.pos.le
    rw [G.width] at h
    constructor
    · exact le_add_of_nonneg_right (mul_nonneg G.pos.le (Nat.cast_nonneg _))
    · linarith

variable {a b : Noises I m} {d e : Name}

lemma earlier (hd : d.1 ≤ n) (off : Off (G.slot d) a b) (j : ℕ) (hj : j < d.1) :
    value (G.nodes a) j = value (G.nodes b) j := by
  have same (k : ℕ) (hk : k < d.1) : G.nodes a k = G.nodes b k := by
    have eq (i : Bool) (t : Fin 3) : a (G.slot (k,i,t)) = b (G.slot (k,i,t)) := by
      apply off
      intro h
      have := congrArg Prod.fst (G.distinct _ d (by exact hk.le.trans hd) hd h)
      exact hk.ne this
    simp only [nodes, eq]
  induction j with
  | zero => rw [value, value, same _ hj]
  | succ j ih => rw [value, value, same _ hj, ih (by omega)]

/-- At equal depths both intercepts are also independent of this slot. -/
lemma intercept (hd : d.1 ≤ n) (off : Off (G.slot d) a b) (he : e.1 ≤ d.1) (x : X) :
    base (G.nodes a) e x = base (G.nodes b) e x := by
  unfold base
  by_cases hz : e.1 = 0
  · simp only [hz, ↓reduceIte]
    rfl
  rw [G.earlier hd off (e.1-1) (by omega)]
  rfl

lemma other (hd : d.1 ≤ n) (off : Off (G.slot d) a b) (he : e.1 ≤ d.1) (ne : d ≠ e) (x : X) :
    atom (G.nodes a) e x = atom (G.nodes b) e x := by
  have same : a (G.slot e) = b (G.slot e) :=
    off _ (fun h => ne (G.distinct d e hd (he.trans hd) h.symm))
  unfold atom
  rw [G.intercept hd off he]
  simp only [nodes, same]

/-- Changing the later atom moves the difference by exactly one grid
step per index. This includes comparisons within the same node. -/
lemma later (hd : d.1 ≤ n) (he : e.1 ≤ d.1) (ne : d ≠ e) (x : X) :
    Fresh A.q G.step (fun a => atom (G.nodes a) d x - atom (G.nodes a) e x) := by
  refine ⟨G.slot d, G.step, G.pos, le_rfl, G.width.ge, ?_⟩
  intro a b off
  dsimp only
  rw [G.other hd off he ne x]
  have same := G.intercept (e := d) hd off le_rfl x
  have eq (c : Noises I m) : atom (G.nodes c) d x =
      if d.2.2 = 1 then base (G.nodes c) d x - (A.q + G.step * (c (G.slot d)).val)
      else base (G.nodes c) d x + (A.q + G.step * (c (G.slot d)).val) := rfl
  rw [eq a, eq b, same]
  split
  · exact le_trans (by linarith only) (neg_le_abs _)
  · exact le_trans (by linarith only) (le_abs_self _)

theorem comparison (hd : d.1 ≤ n) (he : e.1 ≤ n) (ne : d ≠ e) (x : X) :
    Fresh A.q G.step (fun a => atom (G.nodes a) d x - atom (G.nodes a) e x) := by
  rcases le_total e.1 d.1 with h | h
  · exact G.later hd h ne x
  obtain ⟨i, s, pos, mesh, width, shift⟩ := G.later he h ne.symm x
  refine ⟨i, s, pos, mesh, width, fun a b off => (shift a b off).trans_eq ?_⟩
  rw [← abs_neg]
  congr 1
  ring


/-- Deterministic set of candidate names. The unused slots at the
root may be included in the count. -/
def candidates (n M : ℕ) : Finset Name :=
  (Finset.Icc (n-M) n) ×ˢ (Finset.univ : Finset (Bool × Fin 3))

lemma size : Fintype.card ↥(candidates n M) ≤ 6 * (M+1) := by
  rw [Fintype.card_coe]
  simp only [candidates, Finset.card_product, Nat.card_Icc,
    Finset.card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  omega

lemma mem_iff : d ∈ candidates n M ↔ n-M ≤ d.1 ∧ d.1 ≤ n := by simp [candidates]

variable [Fintype I] [DecidableEq I]

/-- On an entire set seen by one formula, the chance of a change in
name is controlled by a list whose size is independent of n and of
the number of points. Accuracy may come via a child collar. -/
theorem stable (B : Set X) (x : X) (hx : x ∈ B) {ρ : ℝ}
    (radius : ∀ y ∈ B, dist y x ≤ ρ)
    (spaced : ∀ a, Spaced (G.nodes a) n)
    (accurate : ∀ a y, y ∈ B → |value (G.nodes a) n y - A.p y| ≤ 6 * A.δ)
    (far : M < n → ∀ y ∈ B, ∀ i, 13 * A.δ ≤ A.ζ * dist (G.portal (n-M) i) y) :
    mass uniform (fun a => ∃ y ∈ B, pick (G.nodes a) n x ≠ pick (G.nodes a) n y) ≤
      (6 * ((M : ℝ) + 1))^2 * (4 * ρ + G.step) / A.q := by
  let J := ↥(candidates n M)
  let C := fun (a : Noises I m) (i : J) (y : B) => atom (G.nodes a) i.1 y.1
  have listed (a : Noises I m) (y : B) : pick (G.nodes a) n y.1 ∈ candidates n M := by
    exact mem_iff.mpr ⟨(spaced a).recent _ (accurate a y.1 y.2)
      (fun h => far h y.1 y.2), (picked _ _ _).1⟩
  let win := fun (a : Noises I m) (y : B) => (⟨_, listed a y⟩ : J)
  let z : B := ⟨x, hx⟩
  have selected (a : Noises I m) (y : B) : C a (win a y) y = value (G.nodes a) n y.1 :=
    (picked _ _ _).2.1.symm
  have hρ : 0 ≤ ρ := dist_nonneg.trans (radius x hx)
  refine (split_probability C win z ?_ ?_ ?_ hρ A.qpos G.pos.le ?_).trans ?_
  · rintro a ⟨y, hy, ne⟩
    exact ⟨⟨y, hy⟩, fun e => ne (congrArg Subtype.val e)⟩
  · intro a i y
    exact (atom_short (G.nodes a) i.1 y.1 x).trans (radius _ y.2)
  · intro a y
    rw [selected, selected]
    exact (short (G.nodes a) n y.1 x).trans (radius _ y.2)
  · intro i j ne
    exact G.comparison (mem_iff.mp i.2).2 (mem_iff.mp j.2).2
      (fun e => ne (Subtype.ext e)) x
  · have hc : (Fintype.card J : ℝ) ≤ 6 * ((M : ℝ) + 1) := by
      exact_mod_cast (size (n := n) (M := M))
    have h := G.pos
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hc 2) (by positivity)) A.qpos.le

/-- A sufficient test entirely in terms of the portal locations and
radial estimates, with no quantification over the grid assignments.
For points in the first collar of a child, the distance to a parent
portal can be bounded via that child's entrance portal. -/
theorem stable_of_geometry (B : Set X) (x o : X) (hx : x ∈ B) {ρ a : ℝ}
    (radius : ∀ y ∈ B, dist y x ≤ ρ)
    (near : ∀ j < n, ∀ i, ∃ k, dist (G.portal j k) (G.portal (j+1) i) ≤ 11 * A.δ / 10)
    (away : ∀ j < n, ∀ i k, A.δ / 10 ≤ dist (G.portal j k) (G.portal (j+1) i))
    (cover : ∀ y ∈ B, ∃ k, dist (G.portal n k) y ≤ 11 * A.δ / 10)
    (width : 3*a ≤ A.δ) (depth : 13 ≤ A.ζ * ((M : ℝ)-1))
    (point : ∀ y ∈ B, (n : ℝ)*A.δ-a ≤ dist o y)
    (level : M < n → ∀ k, dist o (G.portal (n-M) k) ≤ ((n-M : ℕ) : ℝ)*A.δ+2*a) :
    mass uniform (fun b => ∃ y ∈ B, pick (G.nodes b) n x ≠ pick (G.nodes b) n y) ≤
      (6 * ((M : ℝ) + 1))^2 * (4 * ρ + G.step) / A.q := by
  have spaced (b : Noises I m) : Spaced (G.nodes b) n := ⟨near, away⟩
  exact G.stable B x hx radius spaced (fun b y hy => (spaced b).layer y (cover y hy))
    (fun h y hy i => far_of_radial width depth h (point y hy) (level h i))

/-- A standalone grid on a chain may always assign one independent
coordinate to every slot of the used prefix. -/
def canonical (A : Data X) (p : ℕ → Bool → X) (n : ℕ) (hm : 0 < m) :
    Grid A (Fin (n+1) × Bool × Fin 3) m n where
  portal := p
  slot d := (⟨min d.1 n, Nat.lt_succ_of_le (min_le_right _ _)⟩, d.2)
  distinct d e hd he eq := by
    have same := congrArg (fun t : Fin (n+1) × Bool × Fin 3 => t.1.val) eq
    simp only [min_eq_left hd, min_eq_left he] at same
    exact Prod.ext same (congrArg (fun t : Fin (n+1) × Bool × Fin 3 => t.2) eq)
  step := A.q / m
  pos := div_pos A.qpos (by exact_mod_cast hm)
  width := div_mul_cancel₀ _ (by exact_mod_cast hm.ne')

#print axioms earlier
#print axioms intercept
#print axioms other
#print axioms later
#print axioms comparison
#print axioms size
#print axioms mem_iff
#print axioms stable
#print axioms stable_of_geometry
#print axioms canonical
end Grid
end GNRS.Column.Interpolation
