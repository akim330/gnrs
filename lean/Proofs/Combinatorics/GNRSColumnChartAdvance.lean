import Proofs.Combinatorics.GNRSColumnChartModel
import Proofs.Combinatorics.GNRSColumnChartTiling

/-!
# Advancing the list of corrections in one ordered identifier

An ordered increment leaves the old arc untouched. Its actual transverse
coordinate is the one used in the list of previous terms. Append the new
term in the chart's raw orientation, so that one physical sign can be
shared by the entire plane, including negatively oriented identifiers.
-/

noncomputable section
open scoped Classical
namespace GNRS.Column.Root.Contour
open SimpleGraph Finset

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {l : V → V → ℝ} {o : V}
  {R : Root G l o} {D : R.Contour} {K : Set ℝ} {r s κ : ℝ}

namespace Corrections
variable (C : Corrections D)

/-- At the newly used scale remember the old exterior set and sign.
The sign and complement at every previous scale stay unchanged. -/
def push (hr : 0 < r) (ready : C.Ready r) (σ : Bool) (E : Set (R.Index × ℝ)) :
    Corrections D where
  scales := insert r C.scales
  sign t := if t = r then σ else C.sign t
  outside t := if t = r then E else C.outside t
  pos t ht := (mem_insert.mp ht).elim (fun h => h.symm ▸ hr) (C.pos t)
  gap := by
    intro t ht u hu lt
    rcases mem_insert.mp ht with rfl | old
    · exact ready _ ((mem_insert.mp hu).resolve_left lt.ne')
    rcases mem_insert.mp hu with rfl | old'
    · linarith only [ready _ old,hr,lt]
    exact C.gap _ old _ old' lt

variable (hr : 0 < r) (ready : C.Ready r) (σ : Bool) (E : Set (R.Index × ℝ))

omit [Fintype V] in
lemma pushed (gap : 200000000000*s ≤ r) : (C.push hr ready σ E).Ready s := by
  intro t ht
  rcases mem_insert.mp ht with eq | old
  · exact gap.trans_eq eq.symm
  · linarith only [gap,hr,ready _ old]

/-- The history sum changes by exactly the intended new term. -/
lemma push_value (A : Arc D K) (x : R.Index × ℝ) :
    (C.push hr ready σ E).value A x = C.value A x +
      withSign σ (Ordered.shape r (A.coord x) * Ordered.factor D.links.metric E r x) := by
  have ne : r ∉ C.scales := by intro h; linarith only [hr,ready _ h]
  unfold value Ordered.total
  simp only [push, sum_insert ne, ↓reduceIte]
  rw [add_comm]
  refine congrArg (· + _) (sum_congr rfl ?_)
  intro t ht
  have diff : t ≠ r := by rintro rfl; exact ne ht
  simp only [ite_eq_right diff]

#print axioms push
#print axioms pushed
#print axioms push_value
end Corrections

namespace Base

/-- The physical displacement, zero for every ordinary chart. -/
def change (B : Base D K) (κ r : ℝ) (σ : Bool) (E : Set (R.Index × ℝ))
    (x : R.Index × ℝ) : ℝ :=
  match B with
  | .ordered A _ => orderedMove κ r (A.coord x) (Ordered.factor D.links.metric E r x) σ
  | _ => 0

/-- Dormant metadata are immaterial. For every active ordered chart
the readiness check holds, and exactly one scale is inserted. -/
def advance (B : Base D K) (hr : 0 < r) (σ : Bool) (E : Set (R.Index × ℝ)) : Base D K :=
  match B with
  | .ordered A C => .ordered A (if ready : C.Ready r then C.push hr ready σ E else C)
  | _ => B

variable (B : Base D K) (hr : 0 < r) (σ : Bool) (E : Set (R.Index × ℝ))

lemma advance_transv : (B.advance hr σ E).transv = B.transv := by cases B <;> rfl

lemma advance_order : (B.advance hr σ E).isOrdered = B.isOrdered := by cases B <;> rfl

lemma advance_ready (ready : B.Ready r) (gap : 200000000000*s ≤ r) :
    (B.advance hr σ E).Ready s := by
  cases B with
  | zero | cone => trivial
  | ordered A C =>
    change C.Ready r at ready
    rw [advance,dite_eq_left ready]
    exact C.pushed hr ready σ E gap

/-- Conversion of the scale sign is determined once for the whole
identifier. The boolean equality means the signs agree. -/
lemma advance_raw (ready : B.Ready r) (τ : Bool) (κ : ℝ) (x : R.Index × ℝ) :
    withSign τ (κ * (B.advance hr (τ == σ) E).raw x) =
      withSign τ (κ * B.raw x) + B.change κ r σ E x := by
  cases B with
  | zero | cone => exact (add_zero _).symm
  | ordered A C =>
    change C.Ready r at ready
    rw [advance,dite_eq_left ready,raw,raw,C.push_value,change]
    cases τ <;> cases σ <;> simp [orderedMove, Ordered.shape, withSign] <;> ring

#print axioms advance_transv
#print axioms advance_order
#print axioms advance_ready
#print axioms advance_raw
end Base

namespace Model
variable (M : Model D) (hr : 0 < r) (σ : Bool) (E : Set (R.Index × ℝ))

def advance : Model D :=
  { M with base := M.base.advance hr (M.orientation == σ) E }

lemma advance_field (ready : M.base.Ready r) (κ : ℝ) (x : R.Index × ℝ) :
    (M.advance hr σ E).field κ x =
      M.field κ x + M.base.change κ r σ E x := by
  unfold advance field raw
  dsimp only
  rw [M.base.advance_raw hr σ E ready,add_assoc]

#print axioms advance_field
end Model

variable {F : Plane (R.Index × ℝ)} {canOrder : Bool}

namespace Valid
variable (A : Valid D κ r canOrder F)

/-- The correction factor remembers precisely the exterior of the
old identifier. Future clipping can shrink this identifier. -/
def exterior (F : Plane (R.Index × ℝ)) (j : GNRS.Column.Mark) :=
  {y | F.name y ≠ j}

/-- Bare numerical change on ordered regions, without changing any
identifier or the fixed transverse magnitude. -/
def advance (σ : Bool) : Plane (R.Index × ℝ) :=
  { F with field := fun x => F.field x +
      (A.model (F.name x)).base.change κ r σ (exterior F (F.name x)) x }

lemma advance_name (σ : Bool) : (A.advance σ).name = F.name := rfl

/-- The field history, old script and finite identifier set are
preserved for the next smaller scale. -/
def advanced (hr : 0 < r) (gap : 200000000000*s ≤ r) (σ : Bool) :
    Valid D κ s canOrder (A.advance σ) where
  model j := (A.model j).advance hr σ (exterior F j)
  finite := A.finite
  mem := A.mem
  field x := by
    rw [advance_name,Model.advance_field _ _ _ _ (A.ready x)]
    exact congrArg (· + _) (A.field x)
  transv x := by
    rw [advance_name,Model.transv]
    dsimp only [Model.advance]
    rw [Base.advance_transv]
    exact A.transv x
  ready x := Base.advance_ready _ hr ((A.model (F.name x)).orientation == σ)
    (exterior F (F.name x)) (A.ready x) gap
  ordered x := by
    rw [advance_name]
    dsimp only [Model.advance]
    rw [Base.advance_order]
    exact A.ordered x

/-- A skipped clipping or increment step leaves the list ready. -/
def later (le : s ≤ r) : Valid D κ s canOrder F := by
  refine { A with ready := fun x => ?_ }
  have prev := A.ready x
  cases eq : (A.model (F.name x)).base with
  | zero | cone => trivial
  | ordered arc C =>
    rw [eq] at prev
    change C.Ready r at prev
    exact fun t ht => le_trans (by linarith only [le]) (prev t ht)

/-- One full old identifier supplies its model's height window, by
testing the vertical line through the center. -/
lemma window {x : R.Index × ℝ} (hx : F.common D.links.metric x s) (t : ℝ)
    (near : |t-x.2| ≤ s) : t ∈ (A.model (F.name x)).band := by
  have same := hx (x.1,t) (by simpa only [D.links.line_metric] using
    ((D.links.line_metric x.1 x.2 t).le.trans near))
  rw [← same]
  exact A.mem (x.1,t)

/-- The model's path estimate applies to a pair in the common ball. -/
lemma path {x y : R.Index × ℝ} (hx : F.common D.links.metric x s)
    (near : D.links.metric x y ≤ s) :
    D.links.Travel (A.model (F.name x)).band x.1 x.2 y.1 y.2 (D.links.metric x y) :=
  (D.links.shortest x y).in_band (fun t h => A.window hx t (h.trans near))

include A in
lemma slope (hk : 0 ≤ κ) (tiny : κ ≤ 1/1000000) (x y : R.Index × ℝ)
    (same : F.common D.links.metric x (D.links.metric x y)) :
    |F.field y - F.field x| ≤ D.links.metric x y / 10000 := by
  rw [A.field y,A.field x,same y le_rfl,Model.field,Model.field,withSign_sub,← mul_sub,
    abs_mul,abs_of_nonneg hk]
  have bound := (A.model (F.name x)).base.slope (A.path same le_rfl)
  have step := mul_le_mul tiny bound (abs_nonneg _) (by norm_num)
  exact step.trans (by linarith only [D.links.metric_nonneg x y])

#print axioms advance_name
#print axioms advanced
#print axioms later
#print axioms window
#print axioms path
#print axioms slope
end Valid

end GNRS.Column.Root.Contour
