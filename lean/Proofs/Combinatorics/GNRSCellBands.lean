import Proofs.Combinatorics.GNRSCellWeight
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Dyadic bands for the changing-lengths cells

Cut the first family by open bands on its capped interior distance,
using a fixed parity of exponents. Within each band use a further
partition at one sixteenth of the lower radius. A vertex of positive
weight always has a suitable parity and band with room for an entire
padded ball. These facts only use the second, shortened metric.
-/

noncomputable section
namespace GNRS.Cells

/-- Dyadic band radius. Negative exponents are allowed even if the
original demands all have distances at least one. -/
def rad (j : ℤ) : ℝ := 2 ^ j
def size (j : ℤ) : ℝ := rad j / 16
def parity (j : ℤ) : Bool := decide (j % 2 = 1)

lemma rad_pos (j) : 0 < rad j := zpow_pos (by norm_num : (0 : ℝ) < 2) _
lemma size_pos (j) : 0 < size j := div_pos (rad_pos j) (by norm_num)

/-- Consecutive indices of one parity give disjoint open bands. -/
lemma next {j k : ℤ} (hlt : j < k) (he : parity j = parity k) :
    4 * rad j ≤ rad k := by
  have h : j + 2 ≤ k := by
    unfold parity at he
    simp only [decide_eq_decide] at he
    omega
  calc
    _ = rad (j+2) := by
      unfold rad
      rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      norm_num
      ring
    _ ≤ _ := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) h

lemma same {u : ℝ} {j k : ℤ} (hj : u ∈ Set.Ioo (rad j) (4 * rad j))
    (hk : u ∈ Set.Ioo (rad k) (4 * rad k)) (he : parity j = parity k) : j = k := by
  rcases lt_trichotomy j k with h | h | h
  · exact (hj.2.not_ge ((next h he).trans hk.1.le)).elim
  · exact h
  · exact (hk.2.not_ge ((next h he.symm).trans hj.1.le)).elim

lemma middle {u : ℝ} (hu : 0 < u) :
    ∃ j : ℤ, 4 * rad j / 3 ≤ u ∧ u ≤ 8 * rad j / 3 := by
  obtain ⟨j, hl, hr⟩ := exists_mem_Ico_zpow
    (show 0 < 3 * u / 4 by linarith only [hu]) (by norm_num : (1 : ℝ) < 2)
  rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one] at hr
  refine ⟨j, ?_, ?_⟩ <;> unfold rad <;> linarith only [hl, hr]

namespace Family

variable {X ι : Type*} [MetricSpace X] (P : Family X ι)

/-- Only one preferred scale per vertex is needed, since the first
weight is already fixed before the additional partitions are drawn. -/
def index (x : X) : ℤ :=
  if h : 0 < P.weight x then (middle h).choose else 0

lemma index_spec {x : X} (hx : 0 < P.weight x) :
    4 * rad (P.index x) / 3 ≤ P.weight x ∧ P.weight x ≤ 8 * rad (P.index x) / 3 := by
  rw [index, dite_eq_left hx]
  exact (middle hx).choose_spec

variable (J : Finset ℤ) (b : Bool) (L : ℤ → X → X)

/-- Allow empty parts. The three indices specify the band, original
part, and partition label at the band scale. -/
def bands : Family X (J × ι × X) where
  cell p := {x | x ∈ P.cell p.2.1 ∧ parity p.1 = b ∧
      P.weight x ∈ Set.Ioo (rad p.1) (4 * rad p.1) ∧ L p.1 x = p.2.2}
  size p := Cells.size p.1
  pos p := size_pos p.1
  unq := by
    rintro ⟨j,i,v⟩ ⟨k,l,w⟩ x ⟨hi, hj, hu, hv⟩ ⟨hl, hk, ht, hw⟩
    have h₁ : j = k := Subtype.ext (same hu ht (hj.trans hk.symm))
    have h₂ : i = l := P.unq _ _ _ hi hl
    subst k l
    have h₃ : v = w := hv.symm.trans hw
    rw [h₃]

lemma band_in (p : J × ι × X) :
    (P.bands J b L).cell p ⊆ P.cell p.2.1 := fun _ h => h.1

lemma band_size {p : J × ι × X} {x : X} (hx : x ∈ (P.bands J b L).cell p) :
    (P.bands J b L).size p ≤ P.size p.2.1 := by
  change rad p.1 / 16 ≤ _
  linarith only [hx.2.2.1.1, P.le_size hx.1, rad_pos p.1]

lemma band_diam (hd : ∀ j, ∀ x y, L j x = L j y → dist x y ≤ Cells.size j)
    (p : J × ι × X) {x y : X} (hx : x ∈ (P.bands J b L).cell p)
    (hy : y ∈ (P.bands J b L).cell p) : dist x y ≤ (P.bands J b L).size p :=
  hd p.1 x y (hx.2.2.2.trans hy.2.2.2.symm)

/-- The partition ball stays in the correct band because the original
weight has Lipschitz constant one. -/
theorem band_cover {x : X} {i : ι} (hx : x ∈ P.cell i) (hp : 0 < P.weight x)
    (hj : P.index x ∈ J) (hb : parity (P.index x) = b) {α : ℝ} (ha : α ≤ 1)
    (pad : ∀ y, dist x y ≤ α * Cells.size (P.index x) →
      L (P.index x) y = L (P.index x) x) :
    ∀ y, dist x y ≤ α * Cells.size (P.index x) →
      y ∈ (P.bands J b L).cell (⟨P.index x, hj⟩, i, L (P.index x) x) := by
  intro y hy
  have h := hy.trans (mul_le_of_le_one_left (size_pos _).le ha)
  obtain ⟨lo, hi⟩ := P.index_spec hp
  have hs := rad_pos (P.index x)
  unfold Cells.size at h
  refine ⟨?_, hb, ⟨?_, ?_⟩, pad y hy⟩
  · by_contra he
    linarith only [h, lo, hs, P.across hx he]
  · change rad (P.index x) < P.weight y
    linarith only [h, lo, hs, P.step x y]
  · change P.weight y < 4 * rad (P.index x)
    rw [dist_comm] at h
    linarith only [h, hi, hs, P.step y x]

/-- A single padded ball pays both endpoints. The constant 100000 in
the earlier threshold is more than needed for this implication. -/
theorem pair_pad {x y : X} {i : ι} {α : ℝ} (ha : 0 < α) (ha' : α ≤ 1)
    (hxy : dist x y ≤ α * P.size i / 2)
    (pad : ∀ z, dist x z ≤ α * P.size i → z ∈ P.cell i) :
    x ∈ P.cell i ∧ y ∈ P.cell i ∧
      α / 2 * P.size i ≤ P.weight x ∧ α / 2 * P.size i ≤ P.weight y := by
  have h := mul_pos ha (P.pos i)
  have hx := pad x (by rw [dist_self]; exact h.le)
  have hy := pad y (by linarith only [h,hxy])
  have hs := (mul_le_of_le_one_left (P.pos i).le ha')
  have hw := P.padded hx hs (fun z hz => pad z hz.le)
  refine ⟨hx,hy,?_,?_⟩
  · linarith only [hw,h]
  · linarith only [P.step x y,hw,hxy]

lemma fits_pair {x y : X} (hp : 0 < P.weight x) {α : ℝ} (ha : 0 < α)
    (h : 100000 * dist x y ≤ α * P.weight x) :
    dist x y ≤ α * Cells.size (P.index x) / 2 := by
  unfold Cells.size
  linarith only [h, mul_le_mul_of_nonneg_left (P.index_spec hp).2 ha.le, dist_nonneg (x := x) (y := y)]

#print axioms rad_pos
#print axioms size_pos
#print axioms next
#print axioms same
#print axioms middle
#print axioms index_spec
#print axioms band_in
#print axioms band_size
#print axioms band_diam
#print axioms band_cover
#print axioms pair_pad
#print axioms fits_pair

end Family
end GNRS.Cells
