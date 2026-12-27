import Proofs.Combinatorics.GNRSColumnSeparationTransverse
import Proofs.Combinatorics.GNRSColumnSeparationProfile

/-!
# Rejected admission in both ordered orientations

Use the full ordered comparison P in original units before multiplication
by the chart weight. Its correction is a sum of the actual trapezoidal
increments with distance-to-complement factors. A failed sphere test
supplies a shortest path in the narrow band. Correcting its two endpoint
values by the accumulated increments still leaves a large excursion of
the fixed ordered field. This proves the ordered alternative of
`secondary.tex`, lines 222–266 in the pinned planar proof.
-/

noncomputable section
namespace GNRS.Column.Root.Contour
open SimpleGraph Region

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {l : V → V → ℝ} {o : V}
  {R : Root G l o} {D : R.Contour} {K J : Set ℝ} {F : Arc D K}
  {P : R.Index × ℝ → ℝ} {r d : ℝ} {x y : R.Index × ℝ}

namespace Arc

/-- The correction to the fixed comparison field, in length units. -/
def Light (F : Arc D K) (P : R.Index × ℝ → ℝ) : Prop :=
  ∀ x y d, D.links.Travel K x.1 x.2 y.1 y.2 d →
    |(P y - P x) - (F.field y.1 y.2 - F.field x.1 x.2)| ≤ d/10^20

/-- The full ordered field after the finite collection of scheduled
increments. The complement may shrink or grow from scale to scale.
The base coordinate and its signs on the two open arcs stay fixed. -/
def accumulated (F : Arc D K) (scales : Finset ℝ) (sign : ℝ → Bool)
    (exterior : ℝ → Set (R.Index × ℝ)) (x : R.Index × ℝ) :=
  F.field x.1 x.2 + Ordered.total scales sign (F.coord x)
    (fun s => Ordered.factor D.links.metric (exterior s) s x) / 10^22

/-- The estimate uses the disjoint scale supports of each transverse
value, not a bound on the number of updates in the history. -/
theorem light_accumulated (F : Arc D K) {scales : Finset ℝ}
    (pos : ∀ s ∈ scales, 0 < s)
    (gap : ∀ s ∈ scales, ∀ t ∈ scales, s < t → 200000000000 * s ≤ t)
    (sign : ℝ → Bool) (exterior : ℝ → Set (R.Index × ℝ)) :
    F.Light (F.accumulated scales sign exterior) := by
  intro x y d p
  let f := fun v s => Ordered.factor D.links.metric (exterior s) s v
  have bound (s) (hs : s ∈ scales) : 0 ≤ f y s ∧ f y s ≤ 1 ∧ s * |f y s - f x s| ≤ d := by
    obtain ⟨l,h,_⟩ := Ordered.factor_bounds D.links.metric_nonneg (exterior s) (pos s hs) y
    exact ⟨l,h,(Ordered.factor_lip D.links.metric_nonneg D.links.metric_symm
      D.links.metric_triangle (exterior s) (pos s hs) y x).trans (D.links.metric_le p.back.route)⟩
  have transverse : |F.coord y - F.coord x| ≤ 4*d := (F.transverse.travel p).2
  have sum := Ordered.total_lip pos gap sign transverse (f y) (f x) bound
  unfold accumulated
  rw [add_sub_add_comm,add_sub_cancel_left,← sub_div,abs_div,
    abs_of_pos (by norm_num : (0 : ℝ) < 10^22)]
  unfold f at sum
  linarith only [sum,(abs_nonneg _).trans p.height]

/-- The ordered part alone has slope at most four over the band. -/
lemma along (F : Arc D K) (p : D.links.Travel K x.1 x.2 y.1 y.2 d) :
    |F.field y.1 y.2 - F.field x.1 x.2| ≤ 4*d := by
  obtain ⟨i,h⟩ := x
  obtain ⟨j,t⟩ := y
  change D.links.Travel K i h j t d at p
  change |F.field j t - F.field i h| ≤ 4*d
  induction p with
  | start => simp
  | @vertical k s t a prior ht ih =>
    exact (abs_sub_le _ (F.field k s) _).trans
      (by linarith only [ih,F.slope k _ _ ht prior.finish])
  | cross prior sw ih =>
    rw [← F.agree _ _ _ prior.finish sw]
    exact ih

/-- In either orientation the full chart field has slope at most five. -/
lemma Light.lip (light : F.Light P) (p : D.links.Travel K x.1 x.2 y.1 y.2 d) :
    |P y - P x| ≤ 5*d := by
  obtain ⟨l,h⟩ := abs_le.mp (light x y d p)
  obtain ⟨a,b⟩ := abs_le.mp (F.along p)
  have nn := (abs_nonneg _).trans p.height
  exact abs_le.mpr ⟨by linarith only [l,a,nn],by linarith only [h,b,nn]⟩

/-- Remove the previously accumulated correction from the old cutoff
on a pair that has a route of length at most twice the scale. -/
lemma Light.cutoff (light : F.Light P) (hr : 0 < r)
    (p : D.links.Travel K x.1 x.2 y.1 y.2 d) (near : d ≤ 2*r)
    (cut : |P x - P y| ≤ r/10^12) :
    |F.field y.1 y.2 - F.field x.1 x.2| ≤ r/10^11 := by
  obtain ⟨l,h⟩ := abs_le.mp (light x y d p)
  obtain ⟨a,b⟩ := abs_le.mp cut
  exact abs_le.mpr ⟨by linarith only [h,b,near,hr],by linarith only [l,a,near,hr]⟩

end Arc

namespace Region
variable {S : Region D J} {w : S.Point} {c : ℝ}

/-- Admission uses the exact narrow-band sphere, as in the domain
test for a secondary proposal. It also handles an empty sphere. -/
def admits (P : R.Index × ℝ → ℝ) (c r : ℝ) (w : S.Point) (sign : Bool) : Prop :=
  ∀ v : S.Point, S.Here v.col → dist w v = r/10^8 →
    withSign sign c - 65*r/10^10 ≤ withSign sign (P (point v))

/-- Failure for both signs supplies actual shortest sphere paths,
independently of the interpolation noise. -/
theorem rays_of_rejection (wide : S.Wide) (closed : IsClosed J)
    (here : S.Here w.col) (hr : 0 < r) (sub : J ⊆ K) (light : F.Light P)
    (var : |P (point w) - c| ≤ 60*r/10^14)
    (reject : ∀ sign, ¬ admits P c r w sign) : F.Rays J (r/10^11) (point w) := by
  obtain ⟨l,h⟩ := abs_le.mp var
  have down := reject true
  have up := reject false
  unfold admits at down up
  push Not at down up
  obtain ⟨v,hv,eq,dip⟩ := down
  obtain ⟨z,hz,ez,rise⟩ := up
  simp only [withSign,Bool.false_eq_true,↓reduceIte] at dip rise
  have low := wide.shortest closed w v here hv
  have high := wide.shortest closed w z here hz
  rw [eq] at low
  rw [ez] at high
  constructor
  · refine ⟨v.col,v.ht,_,low,by linarith only [hr],?_⟩
    have control := (abs_le.mp (light (point w) (point v) _ (low.enlarge sub))).1
    dsimp only [point] at *
    linarith only [l,dip,control,hr]
  · refine ⟨z.col,z.ht,_,high,by linarith only [hr],?_⟩
    have control := (abs_le.mp (light (point w) (point z) _ (high.enlarge sub))).2
    dsimp only [point] at *
    linarith only [h,rise,control,hr]

/-- The two narrow-band components can differ. -/
theorem ordered_alternative {T : Region D J} {v : T.Point} {e κ : ℝ}
    (wide : S.Wide) (other : T.Wide) (closed : IsClosed J)
    (hw : S.Here w.col) (hv : T.Here v.col) (hr : 0 < r)
    (sub : J ⊆ K) (thin : ∀ h ∈ J, |h-w.ht| ≤ r/10^14)
    (light : F.Light P) (var : |P (point w) - c| ≤ 60*r/10^14)
    (vary : |P (point v) - e| ≤ 60*r/10^14)
    (far : r ≤ D.links.metric (point w) (point v))
    (near : d ≤ 2*r) (p : D.links.Travel K w.col w.ht v.col v.ht d)
    (cut : |P (point w) - P (point v)| ≤ r/10^12) (a b : ℝ) (hk : 0 ≤ κ) :
    (∃ sign, admits P c r w sign ∨ admits P e r v sign) ∨
    ∃ sign : Bool, (2*κ/10^32)*r ≤
      |(a + orderedMove κ r (F.coord (point w)) 1 sign) -
       (b + orderedMove κ r (F.coord (point v)) 1 sign)| := by
  by_cases good : ∃ sign, admits P c r w sign ∨ admits P e r v sign
  · exact .inl good
  have first := rays_of_rejection wide closed hw hr sub light var
    (fun sign yes => good ⟨sign,.inl yes⟩)
  have second := rays_of_rejection other closed hv hr sub light vary
    (fun sign yes => good ⟨sign,.inr yes⟩)
  have close := light.cutoff (x := point w) (y := point v) hr p near cut
  exact .inr (Arc.gain hr sub thin far near p close first second a b hk)

end Region

#print axioms Arc.light_accumulated
#print axioms Arc.along
#print axioms Arc.Light.lip
#print axioms Arc.Light.cutoff
#print axioms Region.rays_of_rejection
#print axioms Region.ordered_alternative

end GNRS.Column.Root.Contour
