import Proofs.Combinatorics.GNRSExtendIntrinsic
import Proofs.Combinatorics.GNRSExtendJoint
import Proofs.Combinatorics.GNRSExtendSweep

/-!
# Marked bits in every small cell

Use `lem:hit` from `Papers/gnrs-article.tex` and the exact one-mass
differences of the component law. The directed drop numerator is
bounded by half the height slack, and marking divides this by another
`2R`. These bounds on a common bit experiment will pay for correcting
the preliminary sweep in `lem:loc`.
-/

noncomputable section
namespace GNRS.Extend
open Assembly Real Cells

variable {V ι : Type*} [MetricSpace V] {R β : ℝ} {T : Set V} {h : V → ℝ}

/-- Within a cell retain the two estimates needed after the marks. -/
def Marked (M : Law V) (h : V → ℝ) (β R : ℝ) (T : Set V) : Prop :=
  ∀ x ∈ T, ∀ y ∈ T, exp (-4) / (2 * R) * (β * dist x y) ≤ M.cost x y ∧
    R * M.dropMass x y ≤ slack h x y / 4

/-- A reference point anywhere in the cell works, since all intrinsic
cell distances already agree with the ambient distances. -/
theorem mark (hr : 0 < R) (diam : ∀ x ∈ T, ∀ y ∈ T, dist x y ≤ R)
    (law : Inside dist h β T) : ∃ M : Law V, M.mass = 1 ∧ Marked M h β R T := by
  rcases T.eq_empty_or_nonempty with he | ⟨p, hp⟩
  · subst T
    exact ⟨Law.blank 1 zero_le_one, Law.blank_mass _ _, fun _ hx => False.elim hx⟩
  obtain ⟨L, hl⟩ := law
  have radius (x : V) (hx : x ∈ T) : L.cost x p ≤ 2 * R :=
    (hl x hx p hp).2.2.trans ((diam x hx p hp).trans (by linarith only [hr]))
  obtain ⟨M, hm, hd, _⟩ := Marking.hit L R p hr radius
  refine ⟨M, hm, ?_⟩
  intro x hx y hy
  obtain ⟨hmass, lo, hi⟩ := hl x hx y hy
  obtain ⟨low, _, drop⟩ := hd x hx y hy
  refine ⟨(mul_le_mul_of_nonneg_left lo (by positivity)).trans low, ?_⟩
  have hdrop := (le_div_iff₀ (mul_pos (by norm_num) hr)).mp drop
  have he := L.drop_twice x y
  unfold slack
  linarith only [hdrop, he, hmass, hi]

/-- Use a simultaneous experiment for every cell, including any empty
ones left by the partition labels. -/
theorem marks [Fintype ι] (P : Family V ι)
    (diam : ∀ i, ∀ x ∈ P.cell i, ∀ y ∈ P.cell i, dist x y ≤ P.size i)
    (law : ∀ i, Inside dist h β (P.cell i)) :
    ∃ M : Law V, M.mass = 1 ∧ ∀ i, Marked M h β (P.size i) (P.cell i) := by
  choose A ha hd using fun i => mark (P.pos i) (diam i) (law i)
  obtain ⟨M, hm, hM⟩ := joint_all P A ha
  refine ⟨M, hm, ?_⟩
  intro i x hx y hy
  obtain ⟨h₁, h₂⟩ := hM i x hx y hy
  rw [h₁, h₂]
  exact hd i x hx y hy

#print axioms Marked
#print axioms mark
#print axioms marks

end GNRS.Extend
