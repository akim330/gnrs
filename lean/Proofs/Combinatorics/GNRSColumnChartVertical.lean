import Proofs.Combinatorics.GNRSColumnChartLocal
import Mathlib.Algebra.Order.Group.MinMax

/-!
# Vertical gluing in transient chart coordinates

These are the slope calculations for the clipping constructions of
`main-packing.tex`, lines 24–137 and `secondary.tex`, lines 24–140.
All fields are in threshold units. A height shield has a uniform
slope bound even though its unscaled slope depends on the band width.
The closed-domain gluing proof does not require the intersection
of a proposal domain with the vertical line to be connected.
-/

noncomputable section
namespace GNRS.Column
open Set

/-- The bound used in Appendix A, restricted to any part of one line. -/
def Vertical (I : Set ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ x ∈ I, ∀ y ∈ I, |f x - f y| ≤ |x - y| / 10000

/-- A shield in actual threshold units. Its width w is in original
units. Its plateau lies 3w/10⁶ above its endpoint value c. On each
outer strip of width 9w/100 this means slope 1/30000. -/
def shield (c a w t : ℝ) : ℝ :=
  c + max 0 (min (3 * w / 1000000) (min (t - a) (a + w - t) / 30000))

/-- Scaling by band width eliminates the large raw slope. This bound
also applies outside the band and at both seams. -/
lemma shield_slope (c a w x y : ℝ) :
    |shield c a w x - shield c a w y| ≤ |x - y| / 30000 := by
  have d : |min (x - a) (a + w - x) - min (y - a) (a + w - y)| ≤ |x - y| := by
    refine (abs_min_sub_min_le_max ..).trans (max_le ?_ ?_)
    · rw [sub_sub_sub_cancel_right]
    · rw [show a + w - x - (a + w - y) = y - x by ring, abs_sub_comm]
  rw [shield, shield, add_sub_add_left_eq_sub]
  refine (abs_max_sub_max_le_max ..).trans (max_le ?_ ?_)
  · rw [sub_self, abs_zero]
    exact div_nonneg (abs_nonneg _) (by norm_num)
  refine (abs_min_sub_min_le_max ..).trans (max_le ?_ ?_)
  · rw [sub_self, abs_zero]
    exact div_nonneg (abs_nonneg _) (by norm_num)
  rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 30000)]
  exact div_le_div_of_nonneg_right d (by norm_num)

/-- The same shield can be used for the actual rebase, including
conversion to the negative comparison orientation. -/
def shieldBranch (offset c a w : ℝ) (σ : Bool) : HeightBranch where
  shift t := offset + withSign σ (shield c a w t)
  slope x y := by
    rw [withSign_sub]
    linarith only [shield_slope c a w x y, abs_nonneg (x - y)]

namespace Vertical
variable {I J : Set ℝ} {f g : ℝ → ℝ} {a b : ℝ}

lemma shield_bound (I : Set ℝ) (c a w : ℝ) : Vertical I (shield c a w) := by
  intro x _ y _
  linarith only [shield_slope c a w x y, abs_nonneg (x - y)]

/-- Ordinary, interpolated and ordered fields have raw slope at most
five. The same bound includes the spatial branch with slope four. -/
lemma spatial (h : ∀ x ∈ I, ∀ y ∈ I, |f x - f y| ≤ 5 * |x - y|)
    {κ : ℝ} (hk : 0 ≤ κ) (small : κ ≤ 1 / 1000000) :
    Vertical I (fun x => κ * f x) := by
  intro x hx y hy
  rw [← mul_sub, abs_mul, abs_of_nonneg hk]
  have hi := mul_le_mul small (h x hx y hy) (abs_nonneg _) (by norm_num)
  linarith only [hi, abs_nonneg (x - y)]

lemma orient (h : Vertical I f) (offset : ℝ) (σ : Bool) :
    Vertical I (fun x => offset + withSign σ (f x)) := by
  intro x hx y hy
  rw [withSign_sub]
  exact h x hx y hy

lemma minimum (hf : Vertical I f) (hg : Vertical I g) :
    Vertical I (fun x => min (f x) (g x)) :=
  fun x hx y hy => (abs_min_sub_min_le_max ..).trans (max_le (hf x hx y hy) (hg x hx y hy))

lemma maximum (hf : Vertical I f) (hg : Vertical I g) :
    Vertical I (fun x => max (f x) (g x)) :=
  fun x hx y hy => (abs_max_sub_max_le_max ..).trans (max_le (hf x hx y hy) (hg x hx y hy))

lemma restrict (hf : Vertical I f) (sub : J ⊆ I) : Vertical J f :=
  fun x hx y hy => hf x (sub hx) y (sub hy)

/-- Between an inside and outside point there is a boundary point.
Apply preconnectedness to the closures of the domain and complement.
The segment length splits exactly at the chosen point. -/
lemma seam {x y : ℝ} (hx : x ∈ J) (hy : y ∉ J) :
    ∃ z ∈ uIcc x y, z ∈ frontier J ∧ |x - z| + |z - y| = |x - y| := by
  have cover : uIcc x y ⊆ closure J ∪ closure Jᶜ := by
    intro z _
    by_cases h : z ∈ J
    · exact .inl (subset_closure h)
    · exact .inr (subset_closure h)
  obtain ⟨z, hz, hf⟩ := isPreconnected_closed_iff.mp isPreconnected_uIcc
    (closure J) (closure Jᶜ) isClosed_closure isClosed_closure cover
    ⟨x, left_mem_uIcc, subset_closure hx⟩ ⟨y, right_mem_uIcc, subset_closure hy⟩
  refine ⟨z, hz, by rwa [frontier_eq_closure_inter_closure], ?_⟩
  rcases mem_uIcc.mp hz with ⟨h, k⟩ | ⟨h, k⟩
  · rw [abs_of_nonpos (sub_nonpos.mpr h), abs_of_nonpos (sub_nonpos.mpr k),
      abs_of_nonpos (sub_nonpos.mpr (h.trans k))]
    ring
  · rw [abs_of_nonneg (sub_nonneg.mpr k), abs_of_nonneg (sub_nonneg.mpr h),
      abs_of_nonneg (sub_nonneg.mpr (h.trans k))]
    ring

/-- Clamp a proposal g against the old field f in J and keep f outside.
The proposal is only required to have a slope bound on the closure of
the domain inside this interval. -/
lemma clip [DecidablePred (· ∈ J)] (old : Vertical (uIcc a b) f)
    (proposal : Vertical (uIcc a b ∩ closure J) g)
    (margin : ∀ z ∈ uIcc a b ∩ frontier J, g z ≤ f z) :
    Vertical (uIcc a b) (fun t => if t ∈ J then max (f t) (g t) else f t) := by
  have hit := (old.restrict (J := uIcc a b ∩ closure J) inter_subset_left).maximum proposal
  have cross (x y : ℝ) (hx : x ∈ uIcc a b) (hy : y ∈ uIcc a b)
      (xin : x ∈ J) (yout : y ∉ J) :
      |max (f x) (g x) - f y| ≤ |x - y| / 10000 := by
    obtain ⟨z, hz, edge, add⟩ := seam xin yout
    have hz' := uIcc_subset_uIcc hx hy hz
    have left := hit x ⟨hx, subset_closure xin⟩ z ⟨hz', edge.1⟩
    dsimp only at left
    rw [max_eq_left (margin z ⟨hz', edge⟩)] at left
    exact (abs_sub_le _ (f z) _).trans (by linarith only [left, old z hz' y hy, add])
  intro x hx y hy
  dsimp only
  split_ifs with xin yin yin
  · exact hit x ⟨hx, subset_closure xin⟩ y ⟨hy, subset_closure yin⟩
  · exact cross x y hx hy xin yin
  · rw [abs_sub_comm, abs_sub_comm x y]
    exact cross y x hy hx yin xin
  · exact old x hx y hy

/-- The simultaneous maximum of finitely many extended proposals costs
no extra slope. The empty list leaves the old field unchanged. -/
lemma combine (old : Vertical I f) (proposals : List (ℝ → ℝ))
    (good : ∀ g ∈ proposals, Vertical I g) :
    Vertical I (proposals.foldr (fun g h t => max (g t) (h t)) f) := by
  induction proposals with
  | nil => exact old
  | cons g gs ih =>
    exact (good g List.mem_cons_self).maximum
      (ih (fun h hh => good h (List.mem_cons_of_mem _ hh)))

end Vertical

#print axioms shield_slope
#print axioms shieldBranch
#print axioms Vertical.shield_bound
#print axioms Vertical.spatial
#print axioms Vertical.orient
#print axioms Vertical.minimum
#print axioms Vertical.maximum
#print axioms Vertical.restrict
#print axioms Vertical.seam
#print axioms Vertical.clip
#print axioms Vertical.combine

end GNRS.Column
