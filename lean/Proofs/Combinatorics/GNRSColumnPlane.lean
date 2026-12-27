import Proofs.Combinatorics.GNRSColumnTape

/-!
# Recording numerical fields on a common tape

The arithmetic of a scale does not depend on how many signs are
available in the full schedule. A numerical identifier has a code for
the winning formula and a list of height changes for interpreting
the labels. Distinct formulas may share this list. We turn each
history of numerical updates into actual frames on a fixed tape.
-/

noncomputable section
namespace GNRS.Column

/-- A formula identifier together with the rebasings, most recent first. -/
structure Mark where
  code : ℕ
  script : List HeightBranch

/-- A state of one system, in original threshold units. -/
structure Plane (X : Type*) where
  name : X → Mark
  field : X → ℝ
  transv : X → ℝ

namespace Plane
variable {X : Type*} {d : X → X → ℝ} {H P : X → ℝ} {r : ℝ}
  {F G : Plane X} {n : ℕ}

/-- Before the first step, all points use the initial coordinates. -/
def start : Plane X := ⟨fun _ => ⟨0,[]⟩, fun _ => 0, fun _ => 0⟩

/-- A common identifier on the entire closed ball. -/
def common (F : Plane X) (d : X → X → ℝ) (x : X) (r : ℝ) : Prop :=
  ∀ v, d x v ≤ r → F.name v = F.name x

/-- At most n independent signs beyond the initial one are needed. -/
def Bounded (F : Plane X) (n : ℕ) : Prop := ∀ v, (F.name v).script.length ≤ n

/-- Read every chart using the same measure space. -/
def frame (F : Plane X) (n : ℕ) : Frame X Mark (Tape.ofDepth n).μ :=
  ⟨F.name, fun a => (Tape.ofDepth n).read a.script, F.field, F.transv⟩

/-- The field in the old chart is either retained in that orientation
or recorded as zero after a height rebase. -/
def Writes (H : X → ℝ) (F G : Plane X) (P : X → ℝ) (v : X) : Prop :=
  ((G.name v).script = (F.name v).script ∧ G.field v = P v) ∨
    ∃ B : HeightBranch, (G.name v).script = B :: (F.name v).script ∧
      P v = B.shift (H v) ∧ G.field v = 0

/-- The numerical data of an update, prior to interpreting the labels.
At a boundary there is no new identifier or transverse coordinate. -/
structure Edit (d : X → X → ℝ) (H : X → ℝ) (r : ℝ)
    (F G : Plane X) (P : X → ℝ) : Prop where
  pos : 0 < r
  move : ∀ v, |P v - F.field v| ≤ 4*r/1000000
  slope : ∀ x v, 10*d x v ≤ r → F.common d x (d x v) →
    |P v - P x| ≤ d x v / 10000
  record : ∀ v, Writes H F G P v
  boundary : ∀ v w, d v w ≤ r → F.name w ≠ F.name v →
    G.name v = F.name v ∧ G.transv v = F.transv v ∧ G.field v = P v ∧
      (P v = F.field v ∨ (r/20000000000 < F.transv v ∧ F.transv v < 10*r ∧
        |P v - F.field v| ≤ 10*d v w/1000000))

lemma start_bounded : (start : Plane X).Bounded 0 := fun _ => le_rfl

lemma Writes.count {v : X} (h : Writes H F G P v) :
    (G.name v).script.length ≤ (F.name v).script.length + 1 := by
  rcases h with ⟨e,_⟩ | ⟨_,e,_⟩ <;> rw [e] <;> simp

/-- Only a height winner can use the next tape coordinate. -/
lemma Edit.bounded (u : Edit d H r F G P) (h : F.Bounded n) : G.Bounded (n+1) :=
  fun v => (u.record v).count.trans (Nat.succ_le_succ (h v))

lemma Writes.recording {v : X} (h : Writes H F G P v) (size : (F.name v).script.length < n) :
    Recording H (F.frame n) (G.frame n) P v := by
  rcases h with ⟨same,field⟩ | ⟨B,add,win,zero⟩
  · exact .spatial (congrArg (Tape.ofDepth n).read same) field
  · apply Recording.height B win zero
    change ((Tape.ofDepth n).read (G.name v).script).Z =
      ((Tape.ofDepth n).read (F.name v).script).moved B
    rw [add]
    exact Tape.moved B size

/-- A numerical step with a spare coordinate meets the exact update
conditions, simultaneously for every point and every label. -/
theorem Edit.update (u : Edit d H r F G P) (size : ∀ v, (F.name v).script.length < n) :
    Update d H r (F.frame n) (G.frame n) P where
  pos := u.pos
  move := u.move
  slope := u.slope
  record ω v := ((u.record v).recording (size v)).exact ω
  boundary v w hw ne := by
    obtain ⟨same,rest⟩ := u.boundary v w hw ne
    exact ⟨same,congrArg (fun a : Mark => (Tape.ofDepth n).read a.script) same,rest⟩

/-- An idle choice is available for every field already satisfying the
local slope invariant at this scale. -/
theorem idle (H : X → ℝ) (hr : 0 < r)
    (slope : ∀ x v, 10*d x v ≤ r → F.common d x (d x v) →
      |F.field v - F.field x| ≤ d x v / 10000) :
    Edit d H r F F F.field where
  pos := hr
  slope := slope
  move _ := by rw [sub_self,abs_zero]; positivity
  record _ := .inl ⟨rfl,rfl⟩
  boundary _ _ _ _ := ⟨rfl,rfl,rfl,.inl rfl⟩

#print axioms start_bounded
#print axioms Writes.count
#print axioms Edit.bounded
#print axioms Writes.recording
#print axioms Edit.update
#print axioms idle

end Plane
end GNRS.Column
