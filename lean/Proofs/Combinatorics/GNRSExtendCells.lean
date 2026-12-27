import Proofs.Combinatorics.GNRSCellBands
import Proofs.Combinatorics.GNRSChopGraph

/-!
# Padded cells at a variable radius

This is the geometric part of `lem:cells` in `Papers/gnrs-article.tex`.
Apply the construction to any nonnegative contraction `ρ`, including
a constant multiple of distance to the terminals. Every scale can
use the same finite set of partition words. One favorable word and
parity at each vertex suffice, so independence across scales is
unnecessary. Only finitely many dyadic bands need to be kept.
-/

noncomputable section
open scoped Classical
namespace GNRS.Extend
open SimpleGraph Problem Cells Chop Finset

variable {V ι Ω : Type*} {α : ℝ} (ρ : V → ℝ)

/-- Open bands with one parity, cut further by the chosen labels. -/
def bands (J : Finset ℤ) (b : Bool) (L : ℤ → V → V) : Family V (J × V) where
  cell i := {x | parity i.1 = b ∧ ρ x ∈ Set.Ioo (rad i.1) (4 * rad i.1) ∧ L i.1 x = i.2}
  size i := Cells.size i.1
  pos i := size_pos i.1
  unq := by
    rintro ⟨j, v⟩ ⟨k, w⟩ x ⟨hj, hu, hv⟩ ⟨hk, ht, hw⟩
    have he : j = k := Subtype.ext (same hu ht (hj.trans hk.symm))
    subst k
    have hf : v = w := hv.symm.trans hw
    rw [hf]

section Metric
variable [MetricSpace V]

/-- Two deterministic guarantees for every nonempty cell. -/
structure Small (ρ : V → ℝ) (P : Family V ι) : Prop where
  diam : ∀ i, ∀ x ∈ P.cell i, ∀ y ∈ P.cell i, dist x y ≤ P.size i
  away : ∀ i, ∀ x ∈ P.cell i, 16 * P.size i < ρ x

/-- At a favorable draw one cell has comparable size, contains the
required closed ball and gives the central vertex its weight. -/
def Good (ρ : V → ℝ) (α : ℝ) (P : Family V ι) (x : V) : Prop :=
  ∃ i, x ∈ P.cell i ∧ ρ x ≤ 48 * P.size i ∧ α * P.size i ≤ P.weight x ∧
    ∀ y, dist x y ≤ α * P.size i → y ∈ P.cell i

/-- The padding assumption with a single favorable index among a
common family of labels. -/
def Partitions (V Ω : Type*) [MetricSpace V] (α : ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → ∃ L : Ω → V → V,
    (∀ c x y, L c x = L c y → dist x y ≤ r) ∧
    (∀ x, ∃ c, ∀ y, dist x y ≤ α * r → L c y = L c x)

lemma bands_small (J : Finset ℤ) (b : Bool) (L : ℤ → V → V)
    (diam : ∀ j x y, L j x = L j y → dist x y ≤ Cells.size j) :
    Small ρ (bands ρ J b L) := by
  constructor
  · intro i x hx y hy
    exact diam i.1 x y (hx.2.2.trans hy.2.2.symm)
  · intro i x hx
    change 16 * (rad i.1 / 16) < ρ x
    linarith only [hx.2.1.1]

/-- The middle third condition keeps an entire padded ball inside
the open band that contains its center. -/
lemma bands_good (lip : ∀ x y, |ρ x - ρ y| ≤ dist x y) (ha : 0 < α) (hu : α ≤ 1)
    {J : Finset ℤ} {j : ℤ} (hj : j ∈ J) (L : ℤ → V → V) (x : V)
    (middle : 4 * rad j / 3 ≤ ρ x ∧ ρ x ≤ 8 * rad j / 3)
    (pad : ∀ y, dist x y ≤ α * Cells.size j → L j y = L j x) :
    Good ρ α (bands ρ J (parity j) L) x := by
  let P := bands ρ J (parity j) L
  let i : J × V := (⟨j, hj⟩, L j x)
  have hb := mul_le_of_le_one_left (size_pos j).le hu
  have hr := rad_pos j
  have all (y : V) (hy : dist x y ≤ α * Cells.size j) : y ∈ P.cell i := by
    have hl := hy.trans hb
    unfold Cells.size at hl
    obtain ⟨h₁, h₂⟩ := abs_le.mp (lip x y)
    refine ⟨rfl, ?_, pad y hy⟩
    change rad j < ρ y ∧ ρ y < 4 * rad j
    constructor <;> linarith only [middle.1, middle.2, hr, hl, h₁, h₂]
  have hx := all x (by rw [dist_self]; exact (mul_pos ha (size_pos j)).le)
  refine ⟨i, hx, ?_, P.padded hx hb (fun y hy => all y hy.le), all⟩
  change ρ x ≤ 48 * (rad j / 16)
  linarith only [middle.2, hr]

/-- Select one preferred index per vertex. This produces a single
finite cell-index set for all samples and all vertices. -/
theorem cells [Fintype V] (lip : ∀ x y, |ρ x - ρ y| ≤ dist x y)
    (ha : 0 < α) (hu : α ≤ 1) (part : Partitions V Ω α) :
    ∃ J : Finset ℤ, ∃ P : Bool × Ω → Family V (J × V),
      (∀ b, Small ρ (P b)) ∧ ∀ x, 0 < ρ x → ∃ b, Good ρ α (P b) x := by
  let index (x : V) := if hx : 0 < ρ x then (middle hx).choose else 0
  let J := univ.image index
  choose L hd hp using fun j => part _ (size_pos j)
  let P (b : Bool × Ω) := bands ρ J b.1 (fun j => L j b.2)
  refine ⟨J, P, fun b => bands_small ρ _ _ _ (fun j => hd j b.2), ?_⟩
  intro x hx
  have hj : index x ∈ J := mem_image_of_mem index (mem_univ _)
  have hm : 4 * rad (index x) / 3 ≤ ρ x ∧ ρ x ≤ 8 * rad (index x) / 3 := by
    rw [show index x = _ from dite_eq_left hx]
    exact (middle hx).choose_spec
  obtain ⟨c, hc⟩ := hp (index x) x
  exact ⟨(parity (index x), c), bands_good ρ lip ha hu hj (fun j => L j c) x hm hc⟩

end Metric

/-- Both the parity and the word have uniform mass. -/
lemma total (k : ℕ) : (∑ _ : Bool × Word k, prob k / 2) = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [← sum_div, prob_total, Fintype.sum_bool]
  norm_num

/-- Use the proved chopping theorem at arbitrary positive lengths. -/
theorem graph_partitions [Fintype V] {G : SimpleGraph V} {l : V → V → ℝ} {k : ℕ}
    (gc : G.Connected) (hl : Lengths G l) (ex : ¬ Minor (⊤ : SimpleGraph (Fin k)) G) :
    let := hl.metric gc
    Partitions V (Word k) (alpha k) := by
  let := hl.metric gc
  exact fun _ hr => hl.partition gc ex hr

#print axioms bands
#print axioms bands_small
#print axioms bands_good
#print axioms cells
#print axioms total
#print axioms graph_partitions

end GNRS.Extend
