import Proofs.Combinatorics.GNRSAssemblyScheduleRoute
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Slopes for the two separator tests

Section 8, `sub:noise` of `Papers/gnrs-article.tex`. We construct the
distinguished bump (including the factor one sixth) on a padded part.
The launch-distance coefficient and the coefficient of this bump suffice
for all comparisons in a gap test. Different comparisons may use different
coefficients, but share the same padding event.
-/

noncomputable section
namespace GNRS.Assembly
open Metric Problem SimpleGraph

namespace Schedule
variable {V : Type*} [PseudoMetricSpace V]

/-- Distance to the complement of the part of `x`, capped by the part
diameter bound `r`. Treat an empty complement explicitly because real-valued
`infDist` is zero on the empty set. -/
def clearance (label : V → V) (x : V) (r : ℝ) (v : V) : ℝ := by
  classical
  let out := {y | label y ≠ label x}
  exact if _ : out.Nonempty then min (infDist v out) r else r

/-- When `x` is padded, its clearance is at least the padding radius. -/
theorem clearance_ge {label : V → V} {x : V} {α r : ℝ} (hr : 0 ≤ r)
    (ha : α ≤ 1) (pad : ∀ y, dist x y ≤ α * r → label y = label x) :
    α * r ≤ clearance label x r x := by
  have cap := mul_le_of_le_one_left hr ha
  unfold clearance
  dsimp only
  split
  · rename_i ne
    refine le_min ((le_infDist ne).mpr ?_) cap
    exact fun y hy => le_of_not_gt fun lt => hy (pad y lt.le)
  · exact cap

/-- The clearance vanishes outside the part, including when the height
constraints on the bump are both strictly positive. -/
theorem clearance_zero {label : V → V} {x v : V} {r : ℝ} (hr : 0 ≤ r)
    (diam : ∀ y z, label y = label z → dist y z ≤ r) (far : r < dist x v) :
    clearance label x r v = 0 := by
  classical
  have out : v ∈ {y | label y ≠ label x} := fun eq => far.not_ge (diam x v eq.symm)
  unfold clearance
  rw [dite_eq_left (show {y | label y ≠ label x}.Nonempty from ⟨v,out⟩),
    infDist_zero_of_mem out,min_eq_left hr]

/-- Coefficient of the grid variable for `x`'s part at scale `R`.
Here `h` will be distance to the launch station. -/
def bump (h : V → ℝ) (label : V → V) (x : V) (η R : ℝ) (v : V) : ℝ :=
  min (clearance label x (η * R) v)
    (min (max 0 (h v - R / 2)) (max 0 (4 * R - h v))) / 6

/-- Amplitude and support at the scale immediately below `h x`. -/
theorem bump_spec {h : V → ℝ} {label : V → V} {x : V} {η R α : ℝ}
    (hη : 0 ≤ η) (ηsmall : η ≤ 1) (hα : 0 ≤ α) (αsmall : α ≤ 1/8)
    (lo : R ≤ h x) (hi : h x < 2*R)
    (diam : ∀ y z, label y = label z → dist y z ≤ η * R)
    (pad : ∀ y, dist x y ≤ α * (η * R) → label y = label x) :
    α * η / 12 * h x ≤ bump h label x η R x ∧
    ∀ q, η * h x < dist x q → bump h label x η R q = 0 := by
  have pos : 0 ≤ R := by linarith only [lo,hi]
  have hr := mul_nonneg hη pos
  constructor
  · have small := mul_le_of_le_one_left pos ηsmall
    have bound : α * (η * R) ≤ R/8 := by
      linarith only [small,mul_le_mul_of_nonneg_right αsmall hr]
    have clear := clearance_ge hr (show α ≤ 1 by linarith only [αsmall]) pad
    have height := mul_le_mul_of_nonneg_left hi.le (mul_nonneg hα hη)
    unfold bump
    apply (le_div_iff₀ (by norm_num : (0:ℝ) < 6)).mpr
    refine le_min ?_ (le_min (le_max_of_le_right ?_) (le_max_of_le_right ?_))
    · linarith only [clear,height]
    · linarith only [height,bound,lo,pos]
    · linarith only [height,bound,hi,pos]
  · intro q far
    have out := clearance_zero hr diam ((mul_le_mul_of_nonneg_left lo hη).trans_lt far)
    rw [bump,out,min_eq_left (le_min (le_max_left ..) (le_max_left ..)),zero_div]

namespace Route
variable {n k : ℕ} (A : Route V k n)

/-- At its own launch the slope in the coefficient of the distance
function is exactly the distance of the test point to the launch. -/
theorem launch_slope (z : V) (a : ℕ) {p : V} (hp : p ∈ A.P a) :
    A.d z a - A.d p a = A.d z a := by
  rw [d,d,infDist_zero_of_mem (show p ∈ (A.P a : Set V) from hp),sub_zero]

/-- For a far launch, a shortest path from the endpoint to that launch
passes through a near point of the current station. All other near points
therefore have a large difference in launch distance. Far points miss
the support of the distinguished bump. -/
theorem dichotomy {a t : ℕ} {x : V} {K : ℝ}
    (hK : 1 ≤ K) (pos : 0 < A.d x t) (mon : A.d x t ≤ A.d x a)
    (hit : ∃ z ∈ A.P t, dist x z + A.d z a ≤ A.d x a)
    (test : A.d x a ≤ 200 * K * A.d x t ∨
      ∃ p ∈ A.P t, A.d x t = dist x p ∧
        ∀ q ∈ A.P t, dist p q < A.d x t / 4 ∨ 10 * A.d x a < dist p q)
    {q : V} (hq : q ∈ A.P t) :
    A.d x t / 2 ≤ A.d x a - A.d q a ∨
      1 / (2 * (200*K)) * A.d x a < dist x q := by
  have hk : 0 < K := zero_lt_one.trans_le hK
  have den : 0 < 2 * (200*K) := by positivity
  have near (v : V) (hv : v ∈ A.P t) : A.d x t ≤ dist x v := infDist_le_dist_of_mem hv
  rcases test with close | ⟨p,hp,prox,gap⟩
  · right
    apply lt_of_lt_of_le _ (near q hq)
    rw [div_mul_eq_mul_div,one_mul]
    apply (div_lt_iff₀ den).mpr
    linarith only [close,mul_pos hk pos]
  rcases gap q hq with small | far
  · left
    obtain ⟨z,hz,cross⟩ := hit
    have old : 0 ≤ A.d z a := infDist_nonneg
    have short : dist p z < A.d x t / 4 := by
      rcases gap z hz with short | farZ
      · exact short
      linarith only [dist_triangle_left p z x,prox,cross,old,farZ,mon,pos]
    have back : A.d q a ≤ A.d z a + dist q z := infDist_le_infDist_add_dist
    linarith only [near z hz,cross,back,dist_triangle_left q z p,small,short]
  · right
    have radius : 1 / (2 * (200*K)) ≤ 1 := (div_le_iff₀ den).mpr (by linarith only [hK])
    have cap := mul_le_of_le_one_left (pos.le.trans mon) radius
    linarith only [cap,far,dist_triangle_left p q x,prox,mon,pos]

end Route
end Schedule

namespace Decomposition.Chain
open Schedule

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {n k : ℕ} {T : Decomposition G n}
  {i : Fin (n+1)} {x o : V} {l : V → V → ℝ}
  (C : Chain T i) (P : Pieces T k) (gc : G.Connected) (hl : Lengths G l)
  (hx : x ∈ T.bag i) (ho : o ∈ T.bag 0)

/-- Take a shortest path to a nearest point of the launching station.
At the launch itself use that nearest point. The intermediate station
may be as early as the root or as late as the singleton leaf. -/
theorem route_hit {a t : ℕ} (atime : a ≤ t) (tn : t ≤ C.depth+1) :
    let _ := hl.metric gc
    let A := C.route P gc hl hx ho
    ∃ z ∈ A.P t, dist x z + A.d z a ≤ A.d x a := by
  let _ := hl.metric gc
  let A := C.route P gc hl hx ho
  obtain ⟨w,hw,nearest⟩ := (A.P a).finite_toSet.isCompact.exists_infDist_eq_dist
    (Finset.coe_nonempty.mpr (A.nonempty a (atime.trans tn))) x
  change A.d x a = dist x w at nearest
  rcases atime.eq_or_lt with eq | early
  · subst t
    refine ⟨w,hw,?_⟩
    rw [nearest,Route.d,infDist_zero_of_mem hw,add_zero]
  rcases tn.eq_or_lt with eq | late
  · subst t
    exact ⟨x,C.route_leaf P gc hl hx ho, by rw [dist_self,zero_add]⟩
  have hw' : w ∈ C.station x o a := by
    change w ∈ (C.station x o a).toFinite.toFinset at hw
    simpa using hw
  have leaf : x ∈ C.station x o (C.depth+1) := by simp [station]
  obtain ⟨z,hz,cross⟩ := C.splits gc hl hx ho early late le_rfl leaf hw'
  have hz' : z ∈ A.P t := Set.Finite.mem_toFinset _ |>.mpr hz
  change dist x w = dist x z + dist z w at cross
  refine ⟨z,hz',?_⟩
  rw [nearest,cross]
  exact add_le_add le_rfl (infDist_le_dist_of_mem hw)

/-- The geometric slope criterion of `sub:noise` for an actual gap test.
Use the partition guaranteed by the padding hypothesis at the selected
dyadic scale. On one event of weight at least `π`, every comparison has
a slope at least `αηt/12` in either the launch-distance coefficient or
the grid coefficient of this bump, before division by the list constant.
The subsequent finite grid and refresh draws are separate steps. -/
theorem gap_slopes {K α π : ℝ} (hK : 1 ≤ K) (hα : 0 < α) (αsmall : α ≤ 1/8)
    (padding : Padding (distance G l) α π)
    {a t : ℕ} (atime : a ≤ t) (tn : t ≤ C.depth+1) :
    let _ := hl.metric gc
    let A := C.route P gc hl hx ho
    let η := 1 / (2 * (200*K))
    0 < A.d x t →
    (A.d x a ≤ 200 * K * A.d x t ∨
      ∃ p ∈ A.P t, A.d x t = dist x p ∧
        ∀ q ∈ A.P t, dist p q < A.d x t / 4 ∨ 10 * A.d x a < dist p q) →
    ∃ z : ℤ, 2^z ≤ A.d x a ∧ A.d x a < 2*(2^z) ∧
      ∃ (Ω : Type) (_ : Fintype Ω) (w : Ω → ℝ) (label : Ω → V → V),
        (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
        (∀ i p q, label i p = label i q → dist p q ≤ η * 2^z) ∧
        ∃ good : Finset Ω, π ≤ ∑ i ∈ good, w i ∧
          ∀ i ∈ good, ∀ q ∈ A.P t,
            let B := bump (fun v => A.d v a) (label i) x η (2^z)
            α * η / 12 * A.d x t ≤ A.d x a - A.d q a ∨
            α * η / 12 * A.d x t ≤ B x - B q := by
  let _ := hl.metric gc
  let A := C.route P gc hl hx ho
  let η := 1 / (2 * (200*K))
  dsimp only
  intro pos test
  have mon : A.d x t ≤ A.d x a :=
    A.nested _ le_rfl x (C.route_leaf P gc hl hx ho) a t atime tn
  have hit := C.route_hit P gc hl hx ho atime tn
  obtain ⟨z,lo,hi⟩ := exists_mem_Ico_zpow (pos.trans_le mon) (show (1:ℝ) < 2 by norm_num)
  have high : A.d x a < 2 * (2:ℝ)^z := by
    simpa only [zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),zpow_one,mul_comm] using hi
  have hk := zero_lt_one.trans_le hK
  have ηpos : 0 < η := by unfold η; positivity
  have ηsmall : η ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith only [hK])
  obtain ⟨Ω,inst,w,label,nneg,total,diam,pad⟩ := padding (η * 2^z) (by positivity)
  obtain ⟨good,mass,inside⟩ := pad x
  refine ⟨z,lo,high,Ω,inst,w,label,nneg,total,diam,good,mass,?_⟩
  intro i hi q hq
  rcases A.dichotomy hK pos mon hit test hq with near | far
  · left
    have small := mul_le_of_le_one_right hα.le ηsmall
    linarith only [mul_le_mul_of_nonneg_right (small.trans αsmall) pos.le,pos,near]
  · right
    have amp := bump_spec (h := fun v => A.d v a) (x := x) ηpos.le ηsmall
      hα.le αsmall lo high (diam i) (inside i hi)
    rw [amp.2 q far,sub_zero]
    exact (mul_le_mul_of_nonneg_left mon (by positivity)).trans amp.1

#print axioms Schedule.clearance_ge
#print axioms Schedule.clearance_zero
#print axioms Schedule.bump_spec
#print axioms Schedule.Route.launch_slope
#print axioms Schedule.Route.dichotomy
#print axioms route_hit
#print axioms gap_slopes

end Decomposition.Chain
end GNRS.Assembly
