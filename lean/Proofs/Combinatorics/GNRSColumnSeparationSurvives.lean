import Proofs.Combinatorics.GNRSColumnAction
import Proofs.Combinatorics.GNRSColumnChartModel
import Proofs.Combinatorics.GNRSColumnSeparationSeeds

/-!
# Surviving pairs in a fixed numerical frame

The old names and fields determine all the tests. At the common scale a
pair that does not pay in the idle mode satisfies the three cutoffs of
`scale-setup.tex`. Its two old charts are common even on the smaller
balls surrounding the partner. The predicate `Survives` uses only the
broad band, narrow height interval and the descents for the ordinary
chart. The pertinent component, padding and group tests are made when
the endpoint is assigned to a group.
-/

noncomputable section
-- Physical constants include powers of ten up to 160.
set_option maxRecDepth 4000
namespace GNRS.Column.Root.Contour
open SimpleGraph Problem Links.Schedule

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {l : V → V → ℝ} {o : V}
  {R : Root G l o} {D : R.Contour} {F : R.Duo} {r κ : ℝ} {x y : V}
  {I J : Set ℝ} {S : D.Region I}

/-- Idle mode evaluates both unchanged numeric fields. -/
def idle (F : R.Duo) : R.Signal := fun s => (F s).field

/-- Two endpoints named on radius-five balls and in the current distance
bin. Keeping a disjunction about the order of payment lets either endpoint
represent its group. A genuine separating tip pays in both orders. -/
structure Eligible (D : R.Contour) (F : R.Duo) (r : ℝ) (x y : V) : Prop where
  pos : 0 < r
  far : r ≤ distance G l x y
  near : distance G l x y < 2*r
  left : D.links.Together F x (5*r)
  right : D.links.Together F y (5*r)
  unpaid : ¬ D.links.Pays r (1/10^160) F (idle F) x y ∨
    ¬ D.links.Pays r (1/10^160) F (idle F) y x

/-- Actual vertex as a representative of a specified band. -/
def vertex (S : D.Region I) (x : V) (h : (point R x).2 ∈ I) : S.Point :=
  ⟨.inl x,(point R x).2,h⟩

/-- Compare on the entire band using the formula of the old identifier,
irrespective of which later points have left its current region. -/
def oldAt {flag : Bool} {P : Plane (R.Index × ℝ)} (A : D.Valid κ r flag P) (x : V) :=
  A.model (P.name (point R x))

/-- Both descent tests take place in the same broad band. The partner
may belong to another broad component. -/
structure Survives (D : R.Contour) (F : R.Duo) (r : ℝ) (J : Set ℝ)
    {I : Set ℝ} (S : D.Region I) (x y : V) (A : D.Valid (1/10^70) r false (F 0)) : Prop where
  pair : D.Eligible F r x y
  nested : J ⊆ I
  first : (point R x).2 ∈ J
  second : (point R y).2 ∈ J
  down : Region.Descends r ((oldAt A x).raw ∘ Region.point) (vertex S x (nested first))
  partner : Region.Descends r ((oldAt A x).raw ∘ Region.point) (vertex S y (nested second))

namespace Eligible
variable (E : D.Eligible F r x y)

/-- Enter the deterministic tests from the radius-twenty hypothesis
of the one-step theorem. -/
theorem of_unpaid (hr : 0 < r) (far : r ≤ distance G l x y)
    (near : distance G l x y < 2*r) (same : D.links.Together F x (20*r))
    (miss : ¬ D.links.Pays r (1/10^160) F (idle F) x y) :
    D.Eligible F r x y := by
  have h : D.links.metric (point R x) (point R y) < 2*r := by
    rw [point,point,D.links.vertex_metric]
    exact near
  refine ⟨hr,far,near,fun s z hz => same s z (by linarith only [hz,hr]),?_,.inl miss⟩
  intro s z hz
  exact (same s z (by
    linarith only [D.links.metric_triangle (point R x) (point R y) z,h,hz,hr])).trans
    (same s _ (by linarith only [h,hr] : D.links.metric (point R x) (point R y) ≤ 20*r)).symm

include E

lemma same (s : Fin 2) : (F s).name (point R y) = (F s).name (point R x) := by
  apply E.left s
  rw [point,point,D.links.vertex_metric]
  linarith only [E.pos,E.near]

lemma reverse : D.Eligible F r y x :=
  ⟨E.pos,by rw [R.lengths.dist_symm R.connected]; exact E.far,
    by rw [R.lengths.dist_symm R.connected]; exact E.near,E.right,E.left,E.unpaid.symm⟩

/-- In either orientation, missing the old-field gap certificate bounds
both the height difference and the absolute threshold displacement. -/
lemma small (s : Fin 2) :
    |(point R x).2 - (point R y).2| < 1/10^160*r ∧
    |(F s).field (point R x) - (F s).field (point R y)| < 1/10^160*r := by
  by_contra! bad
  have large : 1/10^160*r ≤ |(point R x).2 - (point R y).2| ∨
      1/10^160*r ≤ |(F s).field (point R x) - (F s).field (point R y)| :=
    or_iff_not_imp_left.mpr (fun h => bad (lt_of_not_ge h))
  rcases E.unpaid with l | h
  · exact l (.gap s (E.same s) large)
  · apply h
    apply Links.Pays.gap s (E.same s).symm
    rw [abs_sub_comm,abs_sub_comm (idle F s (point R y))]
    exact large

lemma height : |(point R x).2 - (point R y).2| ≤ r/10^104 := by
  linarith only [E.pos,(E.small 0).1]

/-- The two old identifiers in a fixed system describe the same model. -/
lemma same_model {s : Fin 2} {flag : Bool} (A : D.Valid κ r flag (F s)) :
    oldAt A y = oldAt A x :=
  congrArg A.model (E.same s)

/-- Undo the common chart orientation and remove the common additive
constant. The result is in length units, before multiplication by κ. -/
lemma cutoff {s : Fin 2} {flag : Bool} (A : D.Valid κ r flag (F s)) (hk : 0 < κ) :
    κ * |(oldAt A x).raw (point R x) - (oldAt A x).raw (point R y)| < 1/10^160*r := by
  have v := (E.small s).2
  rw [A.field (point R x),A.field (point R y),E.same s,Model.field,Model.field,
    withSign_sub,← mul_sub,abs_mul,abs_of_pos hk] at v
  exact v

lemma main_cut (A : D.Valid (1/10^70) r false (F 0)) :
    |(oldAt A x).raw (point R x) - (oldAt A x).raw (point R y)| ≤ r/10^27 := by
  linarith only [E.cutoff A (by norm_num),E.pos]

lemma secondary_cut (B : D.Valid (1/10^106) r true (F 1)) :
    |(oldAt B x).raw (point R x) - (oldAt B x).raw (point R y)| ≤ r/10^12 := by
  linarith only [E.cutoff B (by norm_num),E.pos]

end Eligible

/-- The same pair can be used as witness by its other endpoint,
without choosing new geometric data or changing the old formulas. -/
theorem Survives.reverse {A : D.Valid (1/10^70) r false (F 0)}
    (H : D.Survives F r J S x y A) : D.Survives F r J S y x A := by
  refine ⟨H.pair.reverse,H.nested,H.second,H.first,?_,?_⟩
  · rw [H.pair.same_model A]
    exact H.partner
  · rw [H.pair.same_model A]
    exact H.down

#print axioms Eligible.of_unpaid
#print axioms Eligible.same
#print axioms Eligible.reverse
#print axioms Eligible.small
#print axioms Eligible.height
#print axioms Eligible.same_model
#print axioms Eligible.cutoff
#print axioms Eligible.main_cut
#print axioms Eligible.secondary_cut
#print axioms Survives.reverse

end GNRS.Column.Root.Contour
