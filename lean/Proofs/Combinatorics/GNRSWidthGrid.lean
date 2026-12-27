import Proofs.Combinatorics.GNRSWidthCover
import Proofs.Combinatorics.GNRSWidthStation

/-!
# A common dyadic grid of marker levels

At a fixed scale assign each color a different odd residue. Distinct
scales are separated by parity after factoring out the smaller scale.
The spacing is chosen directly from the order threshold. No dyadic
restriction on that common spacing is needed for the parity argument.
-/

noncomputable section
open scoped Classical
namespace GNRS.Width
open Finset

/-- Number of available colors, including the spare color. -/
def colors (k : ℕ) : ℕ := k * coverBound k + 1

/-- Grid unit in units of scale, with consecutive indices in one color
separated by `a/200` after multiplication by this unit. -/
def unit (k : ℕ) (a : ℝ) : ℝ := a / (400 * colors k)

/-- An admissible index at a specified color, for which the full
modulus is twice the number of colors. -/
def Index (k c : ℕ) (j : ℤ) : Prop :=
  ∃ t : ℤ, j = 2 * ((c : ℤ) + (colors k : ℤ) * t) + 1

variable {k c c' : ℕ} {a R r : ℝ} {i j z z' : ℤ}

theorem colors_pos (k : ℕ) : 0 < colors k := Nat.succ_pos _

theorem unit_pos (k : ℕ) (ha : 0 < a) : 0 < unit k a := by
  have := colors_pos k
  unfold unit
  positivity

theorem unit_spacing (k : ℕ) (a : ℝ) : unit k a * (2 * colors k) = a / 200 := by
  have := colors_pos k
  unfold unit
  field_simp
  ring

theorem Index.unique (h : Index k c j) (h' : Index k c' j)
    (hc : c < colors k) (hc' : c' < colors k) : c = c' := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨v, hv⟩ := h'
  have eq : (c : ℤ) + (colors k : ℤ) * u = c' + (colors k : ℤ) * v := by omega
  have mod := congrArg (fun w : ℤ => w % (colors k : ℤ)) eq
  simp only [Int.add_mul_emod_self_left, Int.emod_eq_of_lt (Int.natCast_nonneg c)
    (by exact_mod_cast hc : (c : ℤ) < colors k), Int.emod_eq_of_lt (Int.natCast_nonneg c')
    (by exact_mod_cast hc' : (c' : ℤ) < colors k)] at mod
  exact_mod_cast mod

/-- The nearest grid point from below in one color. -/
theorem index_below (k c : ℕ) (ha : 0 < a) (hr : 0 < R) (v : ℝ) :
    ∃ j : ℤ, Index k c j ∧ |unit k a * R * j - v| ≤ (a / 200) * R := by
  let b := unit k a * R
  let y := v - b * (2 * c + 1)
  let s := b * (2 * colors k)
  have step : s = a / 200 * R := by
    unfold s b
    rw [← unit_spacing k a]
    ring
  have hs : 0 < s := step.symm ▸ (by positivity : 0 < a / 200 * R)
  let t := ⌊y / s⌋
  have lo : (t : ℝ) * s ≤ y := (le_div_iff₀ hs).mp (Int.floor_le _)
  have hi : y < ((t : ℝ) + 1) * s := (div_lt_iff₀ hs).mp (Int.lt_floor_add_one _)
  refine ⟨_, ⟨t, rfl⟩, ?_⟩
  rw [← step, abs_le]
  push_cast
  unfold y s b at *
  constructor <;> linarith only [lo, hi, hs]

/-- Two different integer indices at the same unit have at least
one unit of separation. -/
theorem index_apart (hr : 0 < r) (ne : i ≠ j) :
    r ≤ |r * (i : ℝ) - r * (j : ℝ)| := by
  rcases lt_or_gt_of_ne ne with h | h
  · have a : (i : ℝ) + 1 ≤ j := by exact_mod_cast (show i + 1 ≤ j by omega)
    linarith only [mul_le_mul_of_nonneg_left a hr.le,
      neg_le_abs (r * (i : ℝ) - r * (j : ℝ))]
  · have a : (j : ℝ) + 1 ≤ i := by exact_mod_cast (show j + 1 ≤ i by omega)
    linarith only [mul_le_mul_of_nonneg_left a hr.le, le_abs_self (r * (i : ℝ) - r * (j : ℝ))]

/-- A coarser scale contributes an even multiple in units of the
finer scale, whereas the finer-scale index is odd. -/
theorem finer_apart (ha : 0 < a) (hz : z < z') (h : Index k c i) (j : ℤ) :
    unit k a * (2 : ℝ) ^ z ≤
      |unit k a * (2 : ℝ) ^ z * i - unit k a * (2 : ℝ) ^ z' * j| := by
  let n := (z' - z - 1).toNat
  have he : z' = z + ((n : ℤ) + 1) := by unfold n; omega
  have eq : unit k a * (2 : ℝ) ^ z' * j =
      unit k a * (2 : ℝ) ^ z * ((2 * ((2 : ℤ) ^ n * j) : ℤ) : ℝ) := by
    rw [he, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
      zpow_natCast, zpow_one]
    push_cast
    ring
  rw [eq]
  apply index_apart (mul_pos (unit_pos k ha) (by positivity))
  obtain ⟨u, hu⟩ := h
  omega

#print axioms colors_pos
#print axioms unit_pos
#print axioms unit_spacing
#print axioms Index.unique
#print axioms index_below
#print axioms index_apart
#print axioms finer_apart

end GNRS.Width
