import Proofs.Combinatorics.GNRSColumnSeparationProfile
import Proofs.Combinatorics.GNRSColumnSeparationTransverse
import Proofs.Combinatorics.GNRSColumnPlane

/-!
# Metadata for numerical planes in the planar schedules

Every used identifier describes one raw formula on a fixed height
band. A constant or ordinary cone has no transverse coordinate. An
ordered chart keeps its original arc forever and adds a finite sum
of signed, tapered corrections from its own history. The exterior sets
used in those factors are the ones at the corresponding earlier steps.

The conversion to threshold units uses one constant, one orientation,
and κ. Keeping the orientation outside the raw formula also handles a
negative winning ordered support without changing the stored arc.
-/

noncomputable section
open scoped Classical
namespace GNRS.Column.Root.Contour
open SimpleGraph

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {l : V → V → ℝ} {o : V}
  {R : Root G l o} {D : R.Contour} {K : Set ℝ} {r s κ : ℝ}

/-- A correction records its own sign and the old region complement
at each scale. Both are independent of the evaluation point. -/
structure Corrections (D : R.Contour) where
  scales : Finset ℝ
  sign : ℝ → Bool
  outside : ℝ → Set (R.Index × ℝ)
  pos : ∀ s ∈ scales, 0 < s
  gap : ∀ s ∈ scales, ∀ t ∈ scales, s < t → 200000000000 * s ≤ t

namespace Corrections

def empty (D : R.Contour) : Corrections D where
  scales := ∅
  sign _ := true
  outside _ := ∅
  pos := by simp
  gap := by simp

/-- Every correction in the list predates the next scale by one
full spacing factor. -/
def Ready (C : Corrections D) (r : ℝ) : Prop :=
  ∀ t ∈ C.scales, 200000000000*r ≤ t

def value (C : Corrections D) (A : Arc D K) (x : R.Index × ℝ) : ℝ :=
  Ordered.total C.scales C.sign (A.coord x)
    (fun s => Ordered.factor D.links.metric (C.outside s) s x)

end Corrections

/-- Ordinary charts use intrinsic distance with a finite cap, including
outside their initial component. The old comparison is always in the
positive distance orientation. -/
inductive Base (D : R.Contour) (K : Set ℝ)
  | zero
  | cone (i : R.Index) (h cap : ℝ) (inside : h ∈ K) (pos : 0 < cap)
  | ordered (arc : D.Arc K) (steps : Corrections D)

namespace Base

def raw (B : Base D K) (x : R.Index × ℝ) : ℝ :=
  match B with
  | .zero => 0
  | .cone i h cap _ _ => D.links.capped K i h cap x.1 x.2
  | .ordered arc steps => arc.field x.1 x.2 + steps.value arc x / 10^22

def transv (B : Base D K) (x : R.Index × ℝ) : ℝ :=
  match B with
  | .ordered arc _ => |arc.coord x|
  | _ => 0

def isOrdered : Base D K → Bool
  | .ordered _ _ => true
  | _ => false

def Ready (B : Base D K) (r : ℝ) : Prop :=
  match B with
  | .ordered _ steps => steps.Ready r
  | _ => True

end Base

/-- The old height band and the chart orientation stay common to all
points sharing the identifier. -/
structure Model (D : R.Contour) where
  band : Set ℝ
  closed : IsClosed band
  interval : Set.OrdConnected band
  base : Base D band
  offset : ℝ
  orientation : Bool

namespace Model

def raw (M : Model D) : R.Index × ℝ → ℝ := M.base.raw
def transv (M : Model D) : R.Index × ℝ → ℝ := M.base.transv
def field (M : Model D) (κ : ℝ) (x : R.Index × ℝ) :=
  M.offset + withSign M.orientation (κ * M.raw x)

def start (D : R.Contour) : Model D :=
  ⟨Set.univ,isClosed_univ,Set.ordConnected_univ,.zero,0,true⟩

end Model

/-- Numerical field invariant before the step at scale r. The flag
canOrder is false for A and true for B. Data for names off the actual
range have no obligations. -/
structure Valid (D : R.Contour) (κ r : ℝ) (canOrder : Bool)
    (F : Plane (R.Index × ℝ)) where
  model : GNRS.Column.Mark → Model D
  finite : (Set.range F.name).Finite
  mem : ∀ x : R.Index × ℝ, x.2 ∈ (model (F.name x)).band
  field : ∀ x, F.field x = (model (F.name x)).field κ x
  transv : ∀ x, F.transv x = (model (F.name x)).transv x
  ready : ∀ x, (model (F.name x)).base.Ready r
  ordered : ∀ x, (model (F.name x)).base.isOrdered = true → canOrder = true

/-- Initial charts represent zero on the entire column space. -/
def Valid.start (D : R.Contour) (κ r : ℝ) (canOrder : Bool) :
    Valid D κ r canOrder Plane.start where
  model _ := Model.start D
  finite := by
    exact (Set.finite_singleton (⟨0,[]⟩ : GNRS.Column.Mark)).subset (by rintro _ ⟨x,rfl⟩; rfl)
  mem _ := Set.mem_univ _
  field _ := by simp [Plane.start,Model.start,Model.field,withSign,Model.raw,Base.raw]
  transv _ := rfl
  ready _ := trivial
  ordered _ h := (Bool.false_ne_true h).elim

variable {x y : R.Index × ℝ}

/-- The distance factors are evaluated on the actual old complements.
The total variation is bounded independently of the number of updates. -/
theorem Corrections.lip (steps : Corrections D) (A : Arc D K)
    (p : D.links.Travel K x.1 x.2 y.1 y.2 s) :
    |steps.value A y - steps.value A x| ≤ 68*s := by
  refine Ordered.total_lip steps.pos steps.gap steps.sign (A.transverse.travel p).2 _ _ ?_
  intro u hu
  obtain ⟨lo,hi,_⟩ := Ordered.factor_bounds D.links.metric_nonneg (steps.outside u)
    (steps.pos u hu) y
  refine ⟨lo,hi,?_⟩
  exact (Ordered.factor_lip D.links.metric_nonneg D.links.metric_symm D.links.metric_triangle
    (steps.outside u) (steps.pos u hu) y x).trans (D.links.metric_le p.back.route)

/-- The perturbed ordered comparison differs from its original arc
by at most 10⁻²⁰ times the traveled length. -/
theorem Base.ordered_error (A : Arc D K) (steps : Corrections D)
    (p : D.links.Travel K x.1 x.2 y.1 y.2 s) :
    |(Base.ordered A steps).raw y - (Base.ordered A steps).raw x -
      (A.field y.1 y.2 - A.field x.1 x.2)| ≤ s/10^20 := by
  rw [raw,raw,add_sub_add_comm,add_sub_cancel_left,← sub_div,abs_div,
    abs_of_pos (by norm_num : (0:ℝ) < 10^22)]
  linarith only [steps.lip A p, (abs_nonneg _).trans p.height]

/-- Vertical variation and switch agreement of the original arc add
along a path of arbitrary length. -/
theorem Arc.travel (A : Arc D K) {i j : R.Index} {h t : ℝ}
    (p : D.links.Travel K i h j t s) : |A.field j t - A.field i h| ≤ 4*s := by
  induction p with
  | start => simp
  | @vertical i s t r p ht ih =>
    exact (abs_sub_le _ (A.field i s) _).trans (by linarith only [A.slope i t s ht p.finish, ih])
  | cross p sw ih =>
    rw [← A.agree _ _ _ p.finish sw]
    exact ih

theorem Base.slope (B : Base D K) (p : D.links.Travel K x.1 x.2 y.1 y.2 s) :
    |B.raw y - B.raw x| ≤ 5*s := by
  have nn := (abs_nonneg _).trans p.height
  cases B with
  | zero => simp only [raw,sub_self,abs_zero]; linarith only [nn]
  | cone i h cap _ _ =>
    have a := p.field (a := i) (h := h) (B := cap)
    have b := p.back.field (a := i) (h := h) (B := cap)
    rw [raw,raw,abs_le]
    constructor <;> linarith only [a,b,nn]
  | ordered A steps =>
    have bound := abs_le.mp (ordered_error A steps p)
    have base := abs_le.mp (A.travel p)
    rw [abs_le]
    constructor <;> linarith only [bound.1,bound.2,base.1,base.2,nn]

theorem Base.ordinary (B : Base D K) (plain : B.isOrdered = false)
    (p : D.links.Travel K x.1 x.2 y.1 y.2 s) : |B.raw y - B.raw x| ≤ s := by
  cases B with
  | zero => simpa [raw] using (abs_nonneg _).trans p.height
  | cone i h cap _ _ =>
    have a := p.field (a := i) (h := h) (B := cap)
    have b := p.back.field (a := i) (h := h) (B := cap)
    rw [raw,raw,abs_le]
    constructor <;> linarith only [a,b]
  | ordered => exact (Bool.false_ne_true plain.symm).elim

#print axioms Valid.start
#print axioms Corrections.lip
#print axioms Base.ordered_error
#print axioms Arc.travel
#print axioms Base.slope
#print axioms Base.ordinary
end GNRS.Column.Root.Contour
