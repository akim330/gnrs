import Proofs.Combinatorics.GNRSColumnChartAdvance
import Proofs.Combinatorics.GNRSColumnAction

/-!
# Deterministic ordered increment and no-change modes on two planes

The selected sign is the same in physical coordinates at every point.
These modes introduce no identifiers. Every permitted outcome is legal,
and its metadata satisfy the invariant for an arbitrary sufficiently
smaller next scale. No probability or separation assumption is used.
-/

noncomputable section
open scoped Classical
namespace GNRS.Column.Root.Contour
open SimpleGraph

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {l : V → V → ℝ} {o : V}
  {R : Root G l o} {D : R.Contour} {K : Set ℝ} {r s κ κA κB : ℝ}

namespace Base

/-- Local support and size of a physical displacement. The budget b
can be either the scale or the distance to an exterior point. -/
lemma change_bound (B : Base D K) (hr : 0 < r) (hk : 0 ≤ κ) (tiny : κ ≤ 1/1000000)
    (σ : Bool) (E : Set (R.Index × ℝ)) (x : R.Index × ℝ) {b : ℝ}
    (fac : r * Ordered.factor D.links.metric E r x ≤ b)
    (nz : B.change κ r σ E x ≠ 0) :
    r/20000000000 < B.transv x ∧ B.transv x < 10*r ∧
      |B.change κ r σ E x| ≤ (1 / 1000000 / 10^22) * (10 * b) := by
  cases B with
  | zero | cone => exact (nz rfl).elim
  | ordered A C =>
    have pos := (Ordered.factor_bounds D.links.metric_nonneg E hr x).1
    exact ordered_bound (t := A.coord x) (σ := σ) hr hk tiny pos fac nz

end Base

namespace Valid
variable {F : Plane (R.Index × ℝ)} {canOrder : Bool} (A : Valid D κ r canOrder F)

include A in
/-- A skipped update is legal on the unchanged plane. -/
lemma idle (hr : 0 < r) (hk : 0 ≤ κ) (tiny : κ ≤ 1/1000000) :
    Plane.Edit D.links.metric Prod.snd r F F F.field where
  pos := hr
  move x := by rw [sub_self,abs_zero]; positivity
  slope x y _ same := A.slope hk tiny x y same
  record _ := .inl ⟨rfl,rfl⟩
  boundary _ _ _ _ := ⟨rfl,rfl,rfl,.inl rfl⟩

/-- The exact field change used in the separation estimates. -/
lemma amount (σ : Bool) (x : R.Index × ℝ) :
    (A.advance σ).field x - F.field x = (A.model (F.name x)).base.change κ r σ
      (exterior F (F.name x)) x :=
  add_sub_cancel_left ..

/-- In system A the operation acts as the identity. -/
lemma unchanged {A : Valid D κ r false F} (σ : Bool) : A.advance σ = F := by
  have eq (x : R.Index × ℝ) : (A.advance σ).field x = F.field x := by
    apply sub_eq_zero.mp
    rw [A.amount]
    cases e : (A.model (F.name x)).base with
    | zero | cone => rfl
    | ordered => exact (Bool.false_ne_true (A.ordered x (by rw [e]; rfl))).elim
  exact congrArg (fun f => { F with field := f }) (funext eq)

/-- Increment uses the *pre-step* region complement. When x and y have
distinct identifiers, the factor at x is at most d(x,y)/r. -/
theorem increment_edit (hr : 0 < r) (hk : 0 ≤ κ) (tiny : κ ≤ 1/1000000) (σ : Bool) :
    Plane.Edit D.links.metric Prod.snd r F (A.advance σ) (A.advance σ).field := by
  refine ⟨hr,?_,?_,fun _ => .inl ⟨rfl,rfl⟩,?_⟩
  · intro x
    rw [A.amount]
    by_cases zero : (A.model (F.name x)).base.change κ r σ (exterior F (F.name x)) x = 0
    · rw [zero,abs_zero]; positivity
    have high := (Ordered.factor_bounds D.links.metric_nonneg (exterior F (F.name x)) hr x).2.1
    have cap := mul_le_of_le_one_right hr.le high
    exact (Base.change_bound _ hr hk tiny σ _ x cap zero).2.2.trans (by linarith only [hr])
  · intro x y _ same
    exact (A.advanced hr (s := 0) (by linarith) σ).slope hk tiny x y same
  · intro x y _ ne
    refine ⟨rfl,rfl,rfl,?_⟩
    by_cases zero : (A.advance σ).field x = F.field x
    · exact .inl zero
    right
    rw [A.transv,A.amount]
    have nz := sub_ne_zero.mpr zero
    rw [A.amount] at nz
    have fac := (Ordered.factor_bounds D.links.metric_nonneg
      (exterior F (F.name x)) hr x).2.2 y ne
    obtain ⟨a,b,c⟩ := Base.change_bound _ hr hk tiny σ _ x fac nz
    exact ⟨a,b,c.trans (by linarith only [D.links.metric_nonneg x y])⟩

#print axioms Base.change_bound
#print axioms idle
#print axioms amount
#print axioms unchanged
#print axioms increment_edit
end Valid

variable (F : R.Duo) (A : Valid D κA r false (F 0)) (B : Valid D κB r true (F 1))

/-- At an idle step both planes stay unchanged. -/
def stay (F : R.Duo) : R.Change := ⟨F,fun i => (F i).field⟩

/-- Both planes use the same sign. The type of A rules out any genuine
movement in that system. -/
def increment (σ : Bool) : R.Change :=
  let U : R.Duo := Fin.cases (A.advance σ) (fun _ => B.advance σ)
  ⟨U,fun i => (U i).field⟩

variable (hr : 0 < r) (ha : 0 ≤ κA) (sa : κA ≤ 1/1000000)
  (hb : 0 ≤ κB) (sb : κB ≤ 1/1000000)

include A B hr ha sa hb sb in
theorem stay_legal : D.links.Legal r F (stay F) := by
  intro i
  rcases show i = 0 ∨ i = 1 by omega with rfl | rfl
  · exact A.idle hr ha sa
  · exact B.idle hr hb sb

include hr ha sa hb sb in
theorem increment_legal (σ : Bool) : D.links.Legal r F (increment F A B σ) := by
  intro i
  rcases show i = 0 ∨ i = 1 by omega with rfl | rfl
  · exact A.increment_edit hr ha sa σ
  · exact B.increment_edit hr hb sb σ

/-- The two invariants persist in the same order, at the next scale. -/
def increment_next (hr : 0 < r) (gap : 200000000000*s ≤ r) (σ : Bool) :
    Valid D κA s false ((increment F A B σ).next 0) ×
      Valid D κB s true ((increment F A B σ).next 1) :=
  ⟨A.advanced hr gap σ,B.advanced hr gap σ⟩

lemma increment_left (σ : Bool) : (increment F A B σ).next 0 = F 0 :=
  Valid.unchanged σ

lemma increment_same (σ : Bool) (i : Fin 2) :
    ((increment F A B σ).next i).name = (F i).name := by
  rcases show i = 0 ∨ i = 1 by omega with rfl | rfl <;> rfl

/-- In an ordered region the displacement coincides with the scalar
formula used for the signed two-point separation estimate. -/
lemma increment_ordered (σ : Bool) (x : R.Index × ℝ)
    (arc : D.Arc (B.model ((F 1).name x)).band) (C : Corrections D)
    (h : (B.model ((F 1).name x)).base = .ordered arc C) :
    (increment F A B σ).P 1 x = (F 1).field x +
      orderedMove κB r (arc.coord x)
        (Ordered.factor D.links.metric (Valid.exterior (F 1) ((F 1).name x)) r x) σ := by
  change (B.advance σ).field x = _
  rw [← sub_eq_iff_eq_add', B.amount,h]
  rfl

#print axioms stay
#print axioms increment
#print axioms stay_legal
#print axioms increment_legal
#print axioms increment_next
#print axioms increment_left
#print axioms increment_same
#print axioms increment_ordered

end GNRS.Column.Root.Contour
