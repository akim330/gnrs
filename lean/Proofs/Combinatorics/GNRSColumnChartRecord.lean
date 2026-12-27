import Proofs.Combinatorics.GNRSColumnChartIncrement
import Proofs.Combinatorics.GNRSColumnChartSlope

/-!
# Recording the winning formulas of a clipping update

An accepted spatial formula retains the interpretation of the old signs.
A winning height branch rebases, so the next field is zero there. The
thresholds of these two cases are recorded in the same physical units.

We assign a fresh natural number to each pair (old identifier, winner).
This is possible without a finiteness assumption on the column space or
even on the ambient type of atoms. Only the ranges actually used matter.
The old identifier, and therefore its old model, remains unchanged where
the old branch wins.
-/

noncomputable section
open scoped Classical
namespace GNRS.Column.Root.Contour
open SimpleGraph

variable {V ι : Type*} [Fintype V] {G : SimpleGraph V} {l : V → V → ℝ} {o : V}
  {R : Root G l o} {D : R.Contour} {r s κ : ℝ} {can : Bool}
  {F : Plane (R.Index × ℝ)}

/-- One descriptor per possible fresh formula. Its physical orientation
is already included, before comparing it with the old threshold. -/
inductive Record (D : R.Contour)
  | spatial (M : Model D)
  | height (B : HeightBranch)

namespace Record

def model : Record D → Model D
  | .spatial M => M
  | .height _ => Model.start D

def script (c : Record D) (j : GNRS.Column.Mark) : List HeightBranch :=
  match c with
  | .spatial _ => j.script
  | .height B => B :: j.script

/-- The value in the old sign coordinates. This is used for the
current separation certificate, including at rebasings. -/
def value (c : Record D) (κ : ℝ) (x : R.Index × ℝ) : ℝ :=
  match c with
  | .spatial M => M.field κ x
  | .height B => B.shift x.2

/-- Local obligations on a fresh chart. -/
def Allowed (c : Record D) (can : Bool) (s : ℝ) (x : R.Index × ℝ) :=
  x.2 ∈ c.model.band ∧ c.model.base.Ready s ∧
    (c.model.base.isOrdered = true → can = true)

lemma height_allowed (B : HeightBranch) (x : R.Index × ℝ) :
    (height (D := D) B).Allowed can s x :=
  ⟨Set.mem_univ _,trivial,fun h => (Bool.false_ne_true h).elim⟩

end Record

/-- Data available once the old branch and all proposals have been
compared. A winner remembers a single atom, even at a layer seam. -/
structure Award (D : R.Contour) (ι : Type*) where
  pick : R.Index × ℝ → Option ι
  finite : (Set.range pick).Finite
  desc : ι → Record D

namespace Award
variable (C : Award D ι)

/-- Physical threshold after clipping, before rebase. -/
def signal (F : Plane (R.Index × ℝ)) (κ : ℝ) (x : R.Index × ℝ) : ℝ :=
  match C.pick x with
  | none => F.field x
  | some i => (C.desc i).value κ x

/-- The logical key of a new identifier. This is deliberately independent
of the point within the region of a given fresh atom. -/
def key (F : Plane (R.Index × ℝ)) (x : R.Index × ℝ) := (F.name x, C.pick x)

variable (A : Valid D κ r can F)

include A in
lemma finite_key : (Set.range (C.key F)).Finite :=
  (A.finite.prod C.finite).subset (by
    rintro _ ⟨x,rfl⟩
    exact ⟨⟨x,rfl⟩,⟨x,rfl⟩⟩)

include A in
/-- Enumerate the range above the old codes. No ordering of the atoms
or of the identifiers is used in the stochastic argument. -/
private lemma codes_exist :
    ∃ f : (GNRS.Column.Mark × Option ι) → ℕ,
      Set.InjOn f (Set.range (C.key F)) ∧
        ∀ x y, (F.name y).code < f (C.key F x) := by
  obtain ⟨b,hb⟩ := (A.finite.image GNRS.Column.Mark.code).bddAbove
  let := (C.finite_key A).fintype
  let e := Fintype.equivFin (Set.range (C.key F))
  refine ⟨fun j => if a : j ∈ Set.range (C.key F) then b + 1 + (e ⟨j,a⟩).val else 0, ?_, ?_⟩
  · intro j hj k hk eq
    simp only [dite_eq_left hj, dite_eq_left hk, Nat.add_right_inj] at eq
    exact congrArg Subtype.val (e.injective (Fin.ext eq))
  · intro x y
    have hy : (F.name y).code ≤ b := hb ⟨_, ⟨y,rfl⟩, rfl⟩
    simp only [dite_eq_left (Set.mem_range_self x)]
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_of_le hy) (Nat.le_add_right _ _)

/-- Assign fresh names only to strict winners. -/
def name (x : R.Index × ℝ) : GNRS.Column.Mark :=
  match C.pick x with
  | none => F.name x
  | some i => ⟨(C.codes_exist A).choose (C.key F x), (C.desc i).script (F.name x)⟩

/-- The new name does not depend on the chosen representative in the
ball if both the old name and the winning atom are constant. -/
lemma name_eq {x y : R.Index × ℝ} (old : F.name x = F.name y)
    (win : C.pick x = C.pick y) : C.name A x = C.name A y := by
  simp only [name,key,old,win]

lemma key_eq {x y : R.Index × ℝ} (eq : C.name A x = C.name A y) :
    C.key F x = C.key F y := by
  have hi := (C.codes_exist A).choose_spec
  have ec := congrArg GNRS.Column.Mark.code eq
  cases hx : C.pick x <;> cases hy : C.pick y <;>
    simp only [name,hx,hy] at eq ec
  · simp only [key,hx,hy,eq]
  · exact ((hi.2 y x).ne ec).elim
  · exact ((hi.2 x y).ne ec.symm).elim
  · exact hi.1 (Set.mem_range_self x) (Set.mem_range_self y) ec

lemma finite_name : (Set.range (C.name A)).Finite := by
  let U := Set.range (C.key F)
  have sub : Set.range (C.name A) ⊆
      (fun j : U => C.name A j.property.choose) '' Set.univ := by
    rintro _ ⟨x,rfl⟩
    let j : U := ⟨C.key F x,x,rfl⟩
    have e : C.key F j.property.choose = C.key F x := j.property.choose_spec
    exact ⟨j,Set.mem_univ _,C.name_eq A (congrArg Prod.fst e) (congrArg Prod.snd e)⟩
  let : Fintype U := (C.finite_key A).fintype
  exact (Set.finite_univ.image _).subset sub

/-- The old model outside a strict winning region, and the model of
the fresh record inside. -/
def chart (x : R.Index × ℝ) : Model D :=
  match C.pick x with
  | none => A.model (F.name x)
  | some i => (C.desc i).model

/-- Decode at an arbitrary point of the region carrying this identifier. -/
def model (j : GNRS.Column.Mark) : Model D :=
  if h : j ∈ Set.range (C.name A) then C.chart A h.choose else Model.start D

lemma decode (x : R.Index × ℝ) : C.model A (C.name A x) = C.chart A x := by
  have h : C.name A x ∈ Set.range (C.name A) := Set.mem_range_self x
  rw [model,dite_eq_left h]
  have e : C.key F h.choose = C.key F x := C.key_eq A h.choose_spec
  have e₁ : F.name h.choose = F.name x := congrArg Prod.fst e
  have e₂ : C.pick h.choose = C.pick x := congrArg Prod.snd e
  simp only [chart,e₁,e₂]

/-- The new metadata, in physical coordinates. -/
def new : Plane (R.Index × ℝ) where
  name := C.name A
  field x := (C.chart A x).field κ x
  transv x := (C.chart A x).transv x

/-- Verify the next invariant directly at the winning atom. The old
models on all other points simply persist to the smaller scale. -/
def valid (le : s ≤ r)
    (ok : ∀ x i, C.pick x = some i → (C.desc i).Allowed can s x) :
    Valid D κ s can (C.new A) where
  model := C.model A
  finite := C.finite_name A
  mem x := by
    simp only [new,decode]
    cases h : C.pick x with
    | none => simpa only [chart,h] using A.mem x
    | some i => simpa only [chart,h] using (ok x i h).1
  field x := by simp only [new,decode]
  transv x := by simp only [new,decode]
  ready x := by
    change (C.model A (C.name A x)).base.Ready s
    rw [C.decode A]
    cases h : C.pick x with
    | none => rw [chart,h]; exact (A.later le).ready x
    | some i => rw [chart,h]; exact (ok x i h).2.1
  ordered x := by
    change (C.model A (C.name A x)).base.isOrdered = true → can = true
    rw [C.decode A]
    cases h : C.pick x with
    | none => rw [chart,h]; exact A.ordered x
    | some i => rw [chart,h]; exact (ok x i h).2.2

lemma writes (x : R.Index × ℝ) :
    Plane.Writes Prod.snd F (C.new A) (C.signal F κ) x := by
  cases h : C.pick x with
  | none =>
    left
    simp [new,name,chart,signal,h,A.field]
  | some i =>
    cases e : C.desc i with
    | spatial M =>
      left
      simp [new,name,chart,signal,h,e,Record.script,Record.model,Record.value]
    | height B =>
      right
      refine ⟨B,?_⟩
      simp only [new,name,chart,signal,h,e,Record.script,Record.model,Record.value]
      simp [Model.start,Model.field,Model.raw,Base.raw,withSign]

/-- A legal clip from the tests on winners, displacements and local
vertical formulas. Switches only need equality in the old region. -/
theorem edit (hr : 0 < r)
    (inside : ∀ x i, C.pick x = some i → F.common D.links.metric x r)
    (movement : ∀ x, |C.signal F κ x - F.field x| ≤ 4*r/1000000)
    (pieces : D.links.Pieces (F.frame 0) (C.signal F κ)) :
    Plane.Edit D.links.metric Prod.snd r F (C.new A) (C.signal F κ) := by
  refine ⟨hr,movement,fun x y _ h => pieces.slope x y h,C.writes A,?_⟩
  intro x y near diff
  have hx : C.pick x = none := by
    cases h : C.pick x with
    | none => rfl
    | some i => exact (diff (inside x i h y near)).elim
  simp only [new,name,chart,signal,hx,A.field,A.transv]
  exact ⟨trivial,trivial,trivial,.inl trivial⟩

#print axioms Record.height_allowed
#print axioms finite_key
#print axioms name_eq
#print axioms key_eq
#print axioms finite_name
#print axioms decode
#print axioms new
#print axioms valid
#print axioms writes
#print axioms edit
end Award
end GNRS.Column.Root.Contour
