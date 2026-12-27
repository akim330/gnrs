import Proofs.Combinatorics.GNRSColumnChartMain
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Algebra.Order.Group.Pointwise.Interval
import Mathlib.Data.Set.Finite.Lemmas

/-!
# Distance boundaries of secondary proposals

The narrow-band distance to the admitted seeds is 1-Lipschitz.
On a ball of paths through the center, if the secondary domain cuts
the ball, its exact boundary also meets the ball. The proof uses the
intermediate value theorem on a single vertical segment of a witnessing
path. Switches have pseudodistance zero, including a chain of switches.
-/

noncomputable section
open scoped Classical
namespace GNRS.Column.Root.Contour.Region
open SimpleGraph Links Interpolation Set

variable {V : Type*} {G : SimpleGraph V} {l : V → V → ℝ} {o : V}
  {R : Root G l o} {D : R.Contour} {J : Set ℝ} {S : Region D J}
  {x y z : S.Point} {r ρ t : ℝ}

/-- Every intermediate value of a short function occurs in the ball
traced by a single permitted path of length at most ρ. -/
lemma path_value (convex : OrdConnected J) (f : S.Point → ℝ)
    (lip : ∀ u v, |f u - f v| ≤ dist u v) (hy : y ∈ ball x ρ)
    (between : t ∈ uIcc (f x) (f y)) : ∃ u ∈ ball x ρ, f u = t := by
  obtain ⟨s,hs,p⟩ := hy
  have reach {i : R.Index} {h a : ℝ} (path : D.links.Travel J x.col x.ht i h a)
      (bound : a ≤ ρ) (bt : t ∈ uIcc (f x) (f ⟨i,h,path.finish⟩)) :
      ∃ u ∈ ball x ρ, f u = t := by
    induction path with
    | start =>
      have v : t ∈ uIcc (f x) (f x) := bt
      rw [uIcc_of_le le_rfl] at v
      exact ⟨x,center x bound,le_antisymm v.1 v.2⟩
    | @cross i j h a p sw ih =>
      have d : dist (⟨i,h,p.finish⟩ : S.Point) ⟨j,h,p.finish⟩ ≤ 0 :=
        ((Travel.start p.finish).cross sw).bounds S.B
      have same : f ⟨i,h,p.finish⟩ = f ⟨j,h,p.finish⟩ :=
        sub_eq_zero.mp (abs_nonpos_iff.mp ((lip _ _).trans d))
      apply ih bound
      rwa [same]
    | @vertical i h k a p endpt ih =>
      let g (s : ℝ) := if hs : s ∈ J then f ⟨i,s,hs⟩ else 0
      have formula (s : ℝ) (hs : s ∈ J) : g s = f ⟨i,s,hs⟩ := dite_eq_left hs
      have seg := convex.uIcc_subset p.finish endpt
      have cont : LipschitzOnWith 1 g (uIcc h k) := by
        apply lipschitzOnWith_iff_dist_le_mul.mpr
        intro u hu v hv
        rw [Real.dist_eq, Real.dist_eq, formula u (seg hu), formula v (seg hv)]
        simp only [NNReal.coe_one, one_mul]
        refine (lip _ _).trans ?_
        have path := (Travel.start (D := D.links) (a := i) (seg hv)).vertical (seg hu)
        exact (path.back.bounds S.B).trans_eq (zero_add _)
      rcases uIcc_subset_uIcc_union_uIcc (b := f ⟨i,h,p.finish⟩) bt with early | late
      · exact ih ((le_add_of_nonneg_right (abs_nonneg _)).trans bound) early
      have target : t ∈ uIcc (g h) (g k) := by
        rw [formula h p.finish,formula k endpt]
        exact late
      obtain ⟨w,hw,eq⟩ := intermediate_value_uIcc cont.continuousOn target
      refine ⟨⟨i,w,seg hw⟩,⟨_,?_,p.vertical (seg hw)⟩,(formula _ (seg hw)).symm.trans eq⟩
      exact (add_le_add_right (abs_sub_left_of_mem_uIcc hw) _).trans bound
  exact reach p hs between

/-- A crossing can occur on either of the two center paths. -/
theorem ball_value (convex : OrdConnected J) (f : S.Point → ℝ)
    (lip : ∀ u v, |f u - f v| ≤ dist u v) (hy : y ∈ ball x ρ) (hz : z ∈ ball x ρ)
    (inside : f y ≤ t) (outside : t < f z) : ∃ u ∈ ball x ρ, f u = t := by
  rcases le_total (f x) t with h | h
  · apply path_value convex f lip hz
    rw [uIcc_of_le (h.trans outside.le)]
    exact ⟨h,outside.le⟩
  · apply path_value convex f lip hy
    rw [uIcc_of_ge (inside.trans h)]
    exact ⟨inside,h⟩

/-- Kept, admitted seeds from one group in one narrow-band component.
The representative used for the comparison may lie in another component. -/
structure Seeds (S : Region D J) where
  points : Set S.Point
  finite : points.Finite
  nonempty : points.Nonempty
  here : ∀ w ∈ points, S.Here w.col

namespace Seeds
variable (F : Seeds S)

/-- Select a nearest seed, using only the geometry. -/
def closest (x : S.Point) :=
  (Set.exists_min_image F.points (dist x) F.finite F.nonempty).choose

lemma member (x : S.Point) : F.closest x ∈ F.points :=
  (Set.exists_min_image F.points (dist x) F.finite F.nonempty).choose_spec.1

def gap (x : S.Point) := dist x (F.closest x)

lemma best (x w : S.Point) (hw : w ∈ F.points) : F.gap x ≤ dist x w :=
  (Set.exists_min_image F.points (dist x) F.finite F.nonempty).choose_spec.2 w hw

lemma at_seed (hw : x ∈ F.points) : F.gap x = 0 :=
  le_antisymm ((F.best x x hw).trans_eq (dist_self _)) dist_nonneg

lemma short (x y : S.Point) : |F.gap x - F.gap y| ≤ dist x y := by
  have one (u v : S.Point) : F.gap u ≤ dist u v + F.gap v :=
    (F.best u _ (F.member v)).trans (dist_triangle u v (F.closest v))
  rw [abs_le]
  constructor <;> linarith only [one x y,one y x,dist_comm x y]

/-- The boundary point u is within 2ρ of the tested point y. The
nearest seed to u need not be the seed closest to y. -/
theorem boundary (convex : OrdConnected J) (hy : y ∈ ball x ρ) (hz : z ∈ ball x ρ)
    (inside : F.gap y ≤ r) (outside : r < F.gap z) :
    ∃ u ∈ ball x ρ, F.gap u = r ∧ dist y u ≤ 2*ρ := by
  obtain ⟨u,hu,eq⟩ := ball_value convex F.gap F.short hy hz inside outside
  obtain ⟨s,hs,p⟩ := between hy hu
  exact ⟨u,hu,eq,(p.bounds S.B).trans hs⟩

/-- Input 0.9d_F on the entire narrow component, using the error
10⁻¹¹r and the contraction slack 1/10 from secondary.tex. -/
theorem interpolate [Fintype V] (w : S.Wide) (hr : 0 < r)
    (width : 10^6*S.a ≤ 1/10*(r/10^11/8)) :
    ∃ A : Data S.Point, Interpolated (fun y => 9/10 * F.gap y) (r/10^11) (1/10) A := by
  refine w.interpolate _ (by positivity) (by norm_num) (by norm_num) ?_ ?_
  · norm_num at width ⊢
    exact width
  intro u v _ d p
  rw [← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 9/10)]
  linarith only [(F.short u v).trans (p.bounds S.B)]

#print axioms path_value
#print axioms ball_value
#print axioms member
#print axioms best
#print axioms at_seed
#print axioms short
#print axioms boundary
#print axioms interpolate
end Seeds
end GNRS.Column.Root.Contour.Region
