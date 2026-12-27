import Proofs.Combinatorics.GNRSColumnAdaptive
import Proofs.Combinatorics.GNRSColumnChartSample
import Proofs.Combinatorics.GNRSColumnCoinGain
import Proofs.Combinatorics.GNRSColumnGeometryMode
import Proofs.Combinatorics.GNRSColumnInterior

/-!
# Uniform payoff and persistence for a single distribution

At a fixed pair, expose first the height offsets and then the radial
ones. Each stage leaves probability at least a half. A successful mode
and a bounded prescription of the shared coins then work for all
choices of interpolation tables. For a pair already paid by the old
coordinates, the idle mode suffices at every offset.

The distribution itself makes no reference to a pair. The same finite
draw gives the small-ball estimate simultaneously at all centers.
-/

noncomputable section
open scoped Classical
set_option maxRecDepth 4000
namespace GNRS.Column.Root.Contour.Stage
open SimpleGraph Problem Separation Links.Schedule

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {l : V → V → ℝ} {o : V}
  {R : Root G l o} {D : R.Contour} {F : R.Duo} {r s M : ℝ} {x y : V}
  {n : ℕ} (Z : D.Stage F r s M n)

/-- A fixed fraction of the conditional coin and mode probability. -/
def gain : ℝ := chance * (1/2) * (1/2)

theorem gain_pos : 0 < gain := by
  -- Leave the combinatorial quota symbolic during normalization.
  unfold gain chance
  generalize (3200000008 : ℕ) = k
  positivity

/-- Applying the lower bound twice allows the relevant broad
component, and hence the radial origin, to depend on the height draw. -/
theorem eligible_gain (hn : 10000 ≤ n) (E : D.Eligible F r x y) :
    gain ≤ Z.sample.prob (fun a => D.links.Pays r (1/10^160) F a.P x y) := by
  unfold sample gain
  have nn := mul_nonneg chance_pos.le (by norm_num : (0:ℝ) ≤ 1/2)
  refine (mul_le_mul_of_nonneg_left (clear_chance Z.pos (point R x).2 hn) nn).trans
    (Draw.prob_bind_ge _ _ _ _ ?_)
  intro h clear
  obtain ⟨k,e,outer,sub,hx,hy,bx,by',nx,ny⟩ := Z.interior h E clear
  refine (mul_le_mul_of_nonneg_left (Z.padded_chance h k x y hn) chance_pos.le).trans
    (Draw.prob_bind_ge _ _ _ _ ?_)
  intro j pad
  exact Z.fixed_gain h j (Z.mode_success h j k e E outer sub hx hy bx by' nx ny pad)

/-- The old chart test is on a single disk at the first endpoint. -/
theorem sample_gain (hn : 10000 ≤ n) (lo : r ≤ distance G l x y)
    (hi : distance G l x y < 2*r) (same : D.links.Together F x (20*r)) :
    gain ≤ Z.sample.prob (fun a => D.links.Pays r (1/10^160) F a.P x y) := by
  by_cases old : D.links.Pays r (1/10^160) F (idle F) x y
  · have half (t : ℝ) (ht : 0 ≤ t) : t * (1/2) ≤ t :=
      mul_le_of_le_one_right ht (by norm_num)
    have le : gain ≤ chance :=
      (half _ (mul_nonneg chance_pos.le (by norm_num))).trans (half _ chance_pos.le)
    exact le.trans (Draw.bind_lower _ _ fun h => Draw.bind_lower _ _ fun j =>
      Z.fixed_stay h j old)
  · exact Z.eligible_gain hn (Eligible.of_unpaid Z.pos lo hi same old)

/-- All four tests concern the very same rows, including rows of
zero mass in the assertion about the next state. -/
theorem oneStep {η : ℝ} (hn : 10000 ≤ n) (fine : 1/(n : ℝ) ≤ η) :
    D.links.OneStep r gain (1/10^160) stepC (1/10^120) η F (D.Prepared s) Z.sample where
  legal j := (Z.sample_valid j).1
  next j := (Z.sample_valid j).2
  persistence _ _ ht rel same := Z.sample_bound ht rel fine same
  success _ _ lo hi same := Z.sample_gain hn lo hi same

#print axioms gain_pos
#print axioms eligible_gain
#print axioms sample_gain
#print axioms oneStep

end GNRS.Column.Root.Contour.Stage

namespace GNRS.Column.Root.Contour
open SimpleGraph

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {l : V → V → ℝ} {o : V}
  {R : Root G l o}

/-- Choose a mesh once for the whole schedule. At every stage choose
a common floor on cone caps from the old charts before taking the draw.
There is no dependence of the constants on that floor. -/
def policy (D : R.Contour) {η : ℝ} (hη : 0 < η) :
    D.links.Policy Stage.gain (1/10^160) stepC (1/10^120) η where
  valid := D.Prepared
  start r _ := prepared_start D r
  step r s hr hs gap F ok := by
    obtain ⟨count,large,fine⟩ := mesh_spec hη
    obtain ⟨M,⟨Z⟩⟩ := Stage.exists_stage ok hr hs gap count
    exact ⟨Z.sample,Z.oneStep large fine⟩

#print axioms policy
end GNRS.Column.Root.Contour
