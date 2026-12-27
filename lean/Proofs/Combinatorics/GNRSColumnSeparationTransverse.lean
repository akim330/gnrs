import Proofs.Combinatorics.GNRSColumnSeparationRectangle
import Proofs.Combinatorics.GNRSColumnSeparationHit

/-!
# Quantitative separation by the signed transverse field

Complete `ord:two-side` of the pinned `ordered.tex`. The distance from
each endpoint to the transverse zero set is bounded below by a common
empty rectangle. The centers use opposite signs because their projected
sweeps lie on opposite arcs. A route in the old band supplies the upper
bounds, so both transverse coordinates are on the plateau of the
secondary increment in original units.
-/

noncomputable section
namespace GNRS.Column.Root.Contour.Arc
open SimpleGraph Metric Separation.Ordered

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {l : V → V → ℝ} {o : V}
  {R : Root G l o} {D : R.Contour} {K J : Set ℝ} {F : Arc D K}
  {r u s : ℝ} {x y z : R.Index × ℝ}

/-- The distance to the unsigned zero set. It is defined using the
actual sup product metric of the field-height pairs. -/
def magnitude (F : Arc D K) (z : R.Index × ℝ) :=
  infDist (F.field z.1 z.2, z.2) F.transverse.zeroSet

/-- The signed auxiliary coordinate used by increments. -/
def coord (F : Arc D K) (z : R.Index × ℝ) := F.transverse.value z.1 z.2

namespace Test
variable (T : F.Test J u x y)
include T

/-- The old band contains a point of the bottom column, so ordinary
real-valued distance to the zero set can be bounded from below. -/
lemma nonempty : F.transverse.zeroSet.Nonempty := by
  refine ⟨(F.field F.a x.2,x.2),F.a,x.2,T.sub T.first.start,rfl,.inl ?_⟩
  exact ite_eq_left (.inl rfl)

/-- A ball of radius ten units around any endpoint avoids the zero
set by the triangle inequality in each coordinate. -/
lemma lower (hz : z.2 ∈ J) (near : |F.field z.1 z.2 - F.field x.1 x.2| ≤ u) :
    10*u ≤ F.magnitude z := by
  apply (le_infDist T.nonempty).mpr
  rintro ⟨v,t⟩ mem
  by_contra! close
  simp only [Prod.dist_eq,Real.dist_eq,max_lt_iff] at close
  rw [abs_sub_comm] at near
  apply T.rectangle _ _ mem
  · have h := abs_sub_le t z.2 x.2
    rw [abs_sub_comm t z.2] at h
    linarith only [T.pos,h,close.2,T.thin z.2 hz]
  · have h := abs_sub_le v (F.field z.1 z.2) (F.field x.1 x.2)
    rw [abs_sub_comm v (F.field z.1 z.2),abs_sub_comm (F.field z.1 z.2) (F.field x.1 x.2)] at h
    linarith only [T.pos,h,close.1,near]

/-- Neither center is on a boundary column. The boolean sign seen by
the discrete projection thus agrees with the actual signed field. -/
lemma sign (hz : z.2 ∈ J) (near : |F.field z.1 z.2 - F.field x.1 x.2| ≤ u) :
    F.coord z = withSign (side F.peak (D.code F.a z.1)) (F.magnitude z) := by
  have interior := T.interior (T.sub hz) (by linarith only [T.thin z.2 hz,T.pos])
    (by linarith only [near,T.pos] : |F.field z.1 z.2 - F.field x.1 x.2| ≤ 200*u)
  rw [coord,Links.Transverse.value,interior]
  rfl

/-- Quantitative opposite signs, without any upper bound on the
distance in the old band. -/
theorem signs :
    (10*u ≤ F.coord x ∧ F.coord y ≤ -(10*u)) ∨
    (10*u ≤ F.coord y ∧ F.coord x ≤ -(10*u)) := by
  have center : |F.field x.1 x.2 - F.field x.1 x.2| ≤ u := by simpa using T.pos.le
  rw [T.sign T.first.start center,T.sign T.second.start T.close]
  have low := T.lower T.first.start center
  have high := T.lower T.second.start T.close
  have opposite := T.opposite
  cases l : side F.peak (D.code F.a x.1) <;> cases k : side F.peak (D.code F.a y.1)
  · exact (opposite (l.trans k.symm)).elim
  · exact .inr ⟨high,neg_le_neg low⟩
  · exact .inl ⟨low,neg_le_neg high⟩
  · exact (opposite (l.trans k.symm)).elim

/-- The old-band route controls the sum of the magnitudes, once the
opposite signs are known. -/
theorem estimates (p : D.links.Travel K x.1 x.2 y.1 y.2 s) :
    10*u ≤ |F.coord x| ∧ 10*u ≤ |F.coord y| ∧
    20*u ≤ |F.coord x - F.coord y| ∧ |F.coord x| + |F.coord y| ≤ 4*s := by
  have travel : |F.coord y - F.coord x| ≤ 4*s := (F.transverse.travel p).2
  rw [abs_sub_comm] at travel
  rcases T.signs with ⟨a,b⟩ | ⟨a,b⟩
  · rw [abs_of_nonneg (by linarith only [a,T.pos] : 0 ≤ F.coord x),
      abs_of_nonpos (by linarith only [b,T.pos] : F.coord y ≤ 0)]
    refine ⟨a,by linarith only [b],?_,?_⟩
    · linarith only [a,b,le_abs_self (F.coord x - F.coord y)]
    · linarith only [travel,le_abs_self (F.coord x - F.coord y)]
  · rw [abs_of_nonpos (by linarith only [b,T.pos] : F.coord x ≤ 0),
      abs_of_nonneg (by linarith only [a,T.pos] : 0 ≤ F.coord y)]
    refine ⟨by linarith only [b],a,?_,?_⟩
    · linarith only [a,b,neg_le_abs (F.coord x - F.coord y)]
    · linarith only [travel,neg_le_abs (F.coord x - F.coord y)]
end Test

/-- The two-side lemma in original length units. A length at most 2r
in the old band suffices; no equality of two infima is needed. -/
theorem two_side (hr : 0 < r) (sub : J ⊆ K) (thin : ∀ h ∈ J, |h-x.2| ≤ r/10^14)
    (far : r ≤ D.links.metric x y) (near : s ≤ 2*r)
    (p : D.links.Travel K x.1 x.2 y.1 y.2 s)
    (close : |F.field y.1 y.2 - F.field x.1 x.2| ≤ r/10^11)
    (left : F.Rays J (r/10^11) x) (right : F.Rays J (r/10^11) y) :
    r/10^10 ≤ |F.coord x| ∧ |F.coord x| ≤ 8*r ∧
    r/10^10 ≤ |F.coord y| ∧ |F.coord y| ≤ 8*r ∧
    |F.coord x - F.coord y| = |F.coord x| + |F.coord y| := by
  have T : F.Test J (r/10^11) x y :=
    ⟨by positivity,sub,fun h hh => by linarith only [thin h hh],
      by linarith only [hr,far],close,left,right⟩
  obtain ⟨lo,hi,_,sum⟩ := T.estimates p
  refine ⟨by linarith only [lo],by linarith only [near,sum,hi,hr],
    by linarith only [hi],by linarith only [near,sum,lo,hr],?_⟩
  rcases T.signs with ⟨a,b⟩ | ⟨a,b⟩
  · rw [abs_of_nonneg (by linarith only [a,hr] : 0 ≤ F.coord x),
      abs_of_nonpos (by linarith only [b,hr] : F.coord y ≤ 0),
      abs_of_nonneg (by linarith only [a,b,hr] : 0 ≤ F.coord x - F.coord y),sub_eq_add_neg]
  · rw [abs_of_nonpos (by linarith only [b,hr] : F.coord x ≤ 0),
      abs_of_nonneg (by linarith only [a,hr] : 0 ≤ F.coord y),
      abs_of_nonpos (by linarith only [a,b,hr] : F.coord x - F.coord y ≤ 0)]
    ring

/-- One common fair sign gives the prescribed ordered increment gain.
The two old fields a,b are measured in threshold units. -/
theorem gain (hr : 0 < r) (sub : J ⊆ K) (thin : ∀ h ∈ J, |h-x.2| ≤ r/10^14)
    (far : r ≤ D.links.metric x y) (near : s ≤ 2*r)
    (p : D.links.Travel K x.1 x.2 y.1 y.2 s)
    (close : |F.field y.1 y.2 - F.field x.1 x.2| ≤ r/10^11)
    (left : F.Rays J (r/10^11) x) (right : F.Rays J (r/10^11) y)
    (a b : ℝ) {κ : ℝ} (hk : 0 ≤ κ) :
    ∃ σ : Bool, (2 * κ / 10^32) * r ≤
      |(a + orderedMove κ r (F.coord x) 1 σ) - (b + orderedMove κ r (F.coord y) 1 σ)| := by
  obtain ⟨l,h,l',h',sign⟩ := two_side hr sub thin far near p close left right
  exact ordered_choice a b hr hk l h l' h' sign

#print axioms Test.nonempty
#print axioms Test.lower
#print axioms Test.sign
#print axioms Test.signs
#print axioms Test.estimates
#print axioms two_side
#print axioms gain

end GNRS.Column.Root.Contour.Arc
