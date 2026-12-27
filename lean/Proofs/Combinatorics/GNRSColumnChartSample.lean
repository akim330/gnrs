import Proofs.Combinatorics.GNRSColumnMode

/-!
# Persistence for the complete random step

Fix a disk of physical radius t in the two old charts. Excluding
both height boundary tests, every mode has the same conditional
upper bound, even after both radial offsets, the orientation, and the
entire coin table have been exposed. Average first over those choices
and then charge the two height tests exactly once.
-/

noncomputable section
open scoped Classical
set_option maxRecDepth 4000
namespace GNRS.Column.Root.Contour.Stage
open SimpleGraph Separation Links.Schedule

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {l : V → V → ℝ} {o : V}
  {R : Root G l o} {D : R.Contour} {F : R.Duo} {r s M t η : ℝ} {x : V}
  {n : ℕ} (Z : D.Stage F r s M n)

include Z in
/-- An upper bound that is valid even for both deterministic modes,
whose loss is exactly zero. -/
lemma loss_nonneg (ht : 0 < t) (fine : 1/(n : ℝ) ≤ η) :
    0 ≤ clipK * (t/r + η) := by
  have nn : 0 ≤ η := le_trans (by positivity) fine
  exact mul_nonneg clipK_nonneg (add_nonneg (div_pos ht Z.pos).le nn)

/-- Conditioning on every choice except the current interpolation
table does not require charging any radial-cell interface. -/
theorem fixed_stability (h j : Noises Bool n) (ht : 0 < t) (rad : t ≤ r/10^58)
    (fine : 1/(n : ℝ) ≤ η)
    (broad : ¬ Boundary (Tiling.step (r/10^64) n) (point R x).2 t (h false))
    (narrow : ¬ Boundary (Tiling.step (r/10^100) n) (point R x).2 t (h true))
    (same : D.links.Together F x t) :
    (Z.fixed h j).prob (fun a => ¬ D.links.Together a.next x t) ≤ clipK * (t/r + η) := by
  apply Draw.bind_upper
  intro m
  apply Draw.bind_upper
  intro c
  unfold mode
  split_ifs
  · rw [Draw.prob_pure,show (stay F).next = F from rfl,ite_eq_right (not_not.mpr same)]
    exact Z.loss_nonneg ht fine
  · exact Z.mainDraw_bound h j c ht rad fine broad same
  · exact Z.secondary_stability h j m.2 c ht rad fine narrow same
  · rw [Draw.prob_pure, ite_eq_right (not_not.mpr (increment_together Z m.2 same))]
    exact Z.loss_nonneg ht fine

/-- The loss event tests all representatives at once. The radius
cutoff is relative, whereas both shifts use physical distances. -/
theorem sample_bound (ht : 0 < t) (rel : t/r ≤ 1/10^120) (fine : 1/(n : ℝ) ≤ η)
    (same : D.links.Together F x t) :
    Z.sample.prob (fun a => ¬ D.links.Together a.next x t) ≤ stepC * (t/r + η) := by
  let bad (h : Noises Bool n) :=
    Boundary (Tiling.step (r/10^64) n) (point R x).2 t (h false) ∨
      Boundary (Tiling.step (r/10^100) n) (point R x).2 t (h true)
  have rad : t ≤ r/10^58 := by
    linarith only [(div_le_iff₀ Z.pos).mp rel,Z.pos]
  unfold sample
  refine (Draw.prob_bind_le _ _ _ bad (Z.loss_nonneg ht fine) ?_).trans ?_
  · intro h good
    apply Draw.bind_upper
    exact fun j => Z.fixed_stability h j ht rad fine
      (fun e => good (.inl e)) (fun e => good (.inr e)) same
  · rw [Draw.noise_prob]
    exact step_bound Z.pos ht Z.count fine false true (point R x).2

#print axioms loss_nonneg
#print axioms fixed_stability
#print axioms sample_bound
end GNRS.Column.Root.Contour.Stage
