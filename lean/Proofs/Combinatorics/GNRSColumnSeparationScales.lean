import Proofs.Combinatorics.GNRSColumnSeparation
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Prod

/-!
# Finite schedules for the planar column construction

Here is the choice of scales and relative mesh from the pinned
`scale-setup.tex` and `assembly.tex`. We pad each residue class at both
ends so all schedules have the same length. Adding scales is harmless
because the estimates of `lower` are uniform in that length. We recover
its geometric bounds from one-step estimates in the actual scale units.
-/

noncomputable section
namespace GNRS.Column.Separation
open Finset

variable {m : ℕ} {p b C M : ℝ}

/-- In schedule i, run the scales in order from k = N down to k = 0.
A negative starting exponent allows arbitrarily small graph distances. -/
def radius (base : ℤ) (i : Fin m) (k : ℕ) : ℝ :=
  (2 : ℝ) ^ (base + ((i.val + m * k : ℕ) : ℤ))

lemma radius_pos (base : ℤ) (i : Fin m) (k : ℕ) : 0 < radius base i k :=
  zpow_pos (by norm_num) _

/-- Moving k steps towards the coarser end multiplies a radius by Q^k. -/
lemma radius_add (base : ℤ) (i : Fin m) (j k : ℕ) :
    radius base i (j + k) = radius base i j * ((2 : ℝ) ^ m) ^ k := by
  unfold radius
  rw [Nat.mul_add, ← Nat.add_assoc, Nat.cast_add, ← add_assoc,
    zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, pow_mul]

/-- A finer radius is the coarser radius times Q^(-k). -/
lemma radius_sub (base : ℤ) (i : Fin m) (j k : ℕ) (hk : k ≤ j) :
    radius base i (j - k) = radius base i j * (((2 : ℝ) ^ m)⁻¹) ^ k := by
  have h := radius_add base i (j - k) k
  rw [Nat.sub_add_cancel hk] at h
  rw [h, inv_pow, mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]

/-- Pick the half-open dyadic interval of a positive distance.
The default value for nonpositive distances is irrelevant. -/
def exponent (d : ℝ) : ℤ :=
  if h : 0 < d then (exists_mem_Ico_zpow h (by norm_num : (1 : ℝ) < 2)).choose else 0

lemma exponent_spec {d : ℝ} (hd : 0 < d) :
    (2 : ℝ) ^ exponent d ≤ d ∧ d < 2 * (2 : ℝ) ^ exponent d := by
  have h := (exists_mem_Ico_zpow hd (by norm_num : (1 : ℝ) < 2)).choose_spec
  rw [exponent, dite_eq_left hd, mul_comm]
  rw [Set.mem_Ico, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one] at h
  exact h

/-- A finite family of distances has a common finite list of schedules.
Only the length of each schedule and its starting exponent depend on the
distance table. In particular the number m of schedules is unchanged. -/
theorem schedules {V : Type*} [Fintype V] (hm : 0 < m) (d : V → V → ℝ) :
    ∃ (base : ℤ) (N : ℕ), ∀ x y, 0 < d x y →
      ∃ (i : Fin m) (j : ℕ), j ≤ N ∧ radius base i j ≤ d x y ∧ d x y < 2 * radius base i j := by
  let absIndex (t : V × V) := (exponent (d t.1 t.2)).natAbs
  let n := univ.sup absIndex
  refine ⟨-(n : ℤ), 2 * n, ?_⟩
  intro x y hd
  have h : (exponent (d x y)).natAbs ≤ n := le_sup (f := absIndex) (mem_univ (x,y))
  let k := (exponent (d x y) + n).toNat
  have hk : k ≤ 2 * n := by unfold k; omega
  let i : Fin m := ⟨k % m, Nat.mod_lt k hm⟩
  refine ⟨i, k / m, (Nat.div_le_self k m).trans hk, ?_⟩
  have eq : -(n : ℤ) + ((i.val + m * (k / m) : ℕ) : ℤ) = exponent (d x y) := by
    dsimp only [i]
    rw [Nat.mod_add_div]
    unfold k
    omega
  simpa only [radius, eq] using exponent_spec hd

/-- One mesh allowance works even for the smallest ratio needed by any
of the finitely many schedules. It can meet any extra positive cutoff. -/
theorem mesh (m N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η < ε ∧ ∀ k ≤ N, η ≤ (((2 : ℝ) ^ m)⁻¹) ^ k := by
  have h : 1 ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
  refine ⟨min (ε / 2) (((2 : ℝ) ^ m)⁻¹ ^ N), by positivity,
    (min_le_left _ _).trans_lt (by linarith), ?_⟩
  intro k hk
  exact (min_le_right _ _).trans
    (pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ h) hk)

/-- At every earlier step the ball of radius 20r is small enough for
the chart persistence estimate. The strict inequality at one step is
among the extra requirements allowed by `exists_spacing`. -/
theorem small_ball {ρ : ℝ} (hρ : 0 < ρ) (hs : 20 / ρ < (2 : ℝ) ^ m)
    (base : ℤ) (i : Fin m) (j k : ℕ) :
    20 * radius base i j / radius base i (j + (k + 1)) < ρ := by
  have hr := radius_pos base i j
  have hQ : 1 ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
  have h := pow_le_pow_right₀ hQ (Nat.le_add_left 1 k)
  rw [pow_one] at h
  have h' := (div_lt_iff₀ hρ).mp (hs.trans_le h)
  rw [div_lt_iff₀ (radius_pos ..), radius_add]
  linarith only [mul_lt_mul_of_pos_right h' hr]

/-- Convert the persistence bound at radius 20r and each later movement
bound in actual scale units into the trial used by the averaging theorem.
The eligibility and success estimates are the local construction inputs. -/
theorem trial_of_scales {Ω : Type*} [Fintype Ω] {w c : Ω → ℝ}
    {d η : ℝ} {base : ℤ} {i : Fin m} {j N : ℕ}
    (hC : 0 ≤ C) (hj : j ≤ N) (hd : radius base i j ≤ d) (hd' : d < 2 * radius base i j)
    (hη : ∀ k ≤ N, η ≤ (((2 : ℝ) ^ m)⁻¹) ^ k)
    (kept : ℕ → Ω → Prop) (success : Ω → Prop)
    (init : ∀ ω, kept (N - j) ω)
    (loss : ∀ k < N - j, mass w (fun ω => kept (k + 1) ω ∧ ¬ kept k ω) ≤
      C * (20 * radius base i j / radius base i (j + (k + 1)) + η))
    (freq : p * mass w (kept 0) ≤ mass w success)
    (hit : ∀ ω, success ω → ∃ cert : ℕ → ℝ, b * radius base i j ≤ cert 0 ∧
      (∀ k < j, cert k - cert (k + 1) ≤ 3 * M * radius base i (j - (k + 1))) ∧
      cert j ≤ c ω) :
    Trial (2 ^ m) p b C M d w c := by
  refine ⟨radius base i j, N - j, j, kept, success, radius_pos .., hd, hd', init, ?_, freq, ?_⟩
  · intro k hk
    refine (loss k hk).trans ?_
    have hr := radius_pos base i j
    rw [radius_add, div_eq_mul_inv, mul_inv, ← inv_pow, ← mul_assoc,
      mul_assoc 20 _ (radius base i j)⁻¹, mul_inv_cancel₀ hr.ne', mul_one]
    have h := hη (k + 1) (by omega)
    have hn : 0 ≤ (((2 : ℝ) ^ m)⁻¹) ^ (k + 1) := by positivity
    linarith only [mul_le_mul_of_nonneg_left h hC, mul_nonneg hC hn]
  · intro ω hω
    obtain ⟨cert, gain, damage, final⟩ := hit ω hω
    refine ⟨cert, gain, ?_, final⟩
    intro k hk
    rw [mul_assoc (3 * M), ← radius_sub base i j (k + 1) hk]
    exact damage k hk

#print axioms radius_pos
#print axioms radius_add
#print axioms radius_sub
#print axioms exponent_spec
#print axioms schedules
#print axioms mesh
#print axioms small_ball
#print axioms trial_of_scales

end GNRS.Column.Separation
