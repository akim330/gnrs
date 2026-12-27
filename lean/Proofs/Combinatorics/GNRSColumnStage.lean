import Proofs.Combinatorics.GNRSColumnTileLaw
import Proofs.Combinatorics.GNRSColumnChartIncrement

/-!
# Legal choices at a single scale

The two planes store fields in physical threshold units. Their gains
are 10⁻⁷⁰ and 10⁻¹⁰⁶ respectively. Corrections are permitted only in
the second plane. A stage chooses the common floor for auxiliary caps
before drawing bands, signs, coins or interpolation tables.
-/

noncomputable section
open scoped Classical
set_option maxRecDepth 4000
namespace GNRS.Column

namespace Draw
variable {X Y : Type*} {p : Y → Prop}

/-- Every sampled row, even one of weight zero. -/
def Every (A : Draw Y) (p : Y → Prop) := ∀ a, p (A.out a)

lemma every_map (A : Draw X) (f : X → Y) (h : ∀ x, p (f x)) : (A.map f).Every p :=
  fun a => h (A.out a)

lemma every_bind (A : Draw X) (B : X → Draw Y) (h : ∀ x, (B x).Every p) :
    (A.bind B).Every p := fun a => h (A.out a.1) a.2

end Draw

namespace Root.Contour
open SimpleGraph Separation Links.Schedule

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {l : V → V → ℝ} {o : V}
  {R : Root G l o} {D : R.Contour} {F : R.Duo} {r s M : ℝ} {n : ℕ}

/-- Both metadata assignments are available for the next state. -/
def Prepared (D : R.Contour) (r : ℝ) (F : R.Duo) :=
  Nonempty (D.Valid (1/10^70) r false (F 0)) ∧ Nonempty (D.Valid (1/10^106) r true (F 1))

lemma prepared_start (D : R.Contour) (r : ℝ) : D.Prepared r (Links.fresh R) :=
  ⟨⟨Valid.start D _ _ _⟩, ⟨Valid.start D _ _ _⟩⟩

/-- Each mode must be legal and propagate the invariant. -/
def Advances (D : R.Contour) (r s : ℝ) (F : R.Duo) (a : R.Change) :=
  D.links.Legal r F a ∧ D.Prepared s a.next

/-- Current parameters and the metadata of each old chart. -/
structure Stage (D : R.Contour) (F : R.Duo) (r s M : ℝ) (n : ℕ) where
  A : D.Valid (1/10^70) r false (F 0)
  B : D.Valid (1/10^106) r true (F 1)
  pos : 0 < r
  small : 0 < s
  gap : 200000000000*s ≤ r
  room : r ≤ M
  caps : ∀ x i h cap hh hp, (oldAt A x).base = Base.cone i h cap hh hp → cap ≤ M
  count : 0 < n

namespace Stage

theorem exists_stage (ok : D.Prepared r F) (hr : 0 < r) (hs : 0 < s)
    (gap : 200000000000*s ≤ r) (hn : 0 < n) :
    ∃ M, Nonempty (D.Stage F r s M n) := by
  obtain ⟨⟨A⟩,⟨B⟩⟩ := ok
  obtain ⟨b,hb,caps⟩ := cap_floor A
  exact ⟨b,⟨A,B,hr,hs,gap,hb,caps,hn⟩⟩

variable (Z : D.Stage F r s M n)

include Z in
lemma smaller : s ≤ r := by linarith only [Z.gap,Z.small]

include Z in
lemma unchanged : D.Advances r s F (stay F) :=
  ⟨stay_legal F Z.A Z.B Z.pos (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    ⟨Z.A.later Z.smaller⟩,⟨Z.B.later Z.smaller⟩⟩

lemma advanced (σ : Bool) : D.Advances r s F (increment F Z.A Z.B σ) :=
  ⟨increment_legal F Z.A Z.B Z.pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) σ,
    ⟨(increment_next F Z.A Z.B Z.pos Z.gap σ).1⟩,⟨(increment_next F Z.A Z.B Z.pos Z.gap σ).2⟩⟩

/-- Broad and narrow offsets occupy the two entries of a grid draw. -/
def broad (h : Noises Bool n) : Tiles D M (r/10^64) n :=
  ⟨div_pos Z.pos (by positivity : (0 : ℝ) < 10^64), h false⟩

def narrow (h : Noises Bool n) : Tiles D M (r/10^100) n :=
  ⟨div_pos Z.pos (by positivity : (0 : ℝ) < 10^100), h true⟩

end Stage

/-- A change in the first system, together with the idle second
system. Both the next frame and the transient fields are explicit. -/
def mainChange (F : R.Duo) (A : D.Valid (1/10^70) r false (F 0))
    {ι : Type*} (C : Award D ι) : R.Change where
  next := Fin.cases (C.new A) (fun _ => F 1)
  P := Fin.cases (C.signal (F 0) (1/10^70)) (fun _ => (F 1).field)

/-- The corresponding change in the second system alone. -/
def secondaryChange (F : R.Duo) (B : D.Valid (1/10^106) r true (F 1))
    {ι : Type*} (C : Award D ι) : R.Change where
  next := Fin.cases (F 0) (fun _ => C.new B)
  P := Fin.cases (F 0).field (fun _ => C.signal (F 1) (1/10^106))

namespace Stage
variable (Z : D.Stage F r s M n)
  {J : Type*} [Fintype J] {ι : J → Type*} {loc : R.Index × ℝ → Option J}
  {C : ∀ j, Award D (ι j)} {σ : Bool}

theorem main_legal (h : Joint Z.A s σ loc C) :
    D.Advances r s F (mainChange F Z.A (Joint.combined loc C)) := by
  refine ⟨?_,⟨h.valid Z.smaller⟩,⟨Z.B.later Z.smaller⟩⟩
  intro i
  rcases show i = 0 ∨ i = 1 by omega with rfl | rfl
  · exact h.legal Z.pos (by norm_num) (by norm_num)
  · exact Z.B.idle Z.pos (by norm_num) (by norm_num)

theorem secondary_legal (h : Joint Z.B s σ loc C) :
    D.Advances r s F (secondaryChange F Z.B (Joint.combined loc C)) := by
  refine ⟨?_,⟨Z.A.later Z.smaller⟩,⟨h.valid Z.smaller⟩⟩
  intro i
  rcases show i = 0 ∨ i = 1 by omega with rfl | rfl
  · exact Z.A.idle Z.pos (by norm_num) (by norm_num)
  · exact h.legal Z.pos (by norm_num) (by norm_num)

end Stage

variable {x : V} {t : ℝ}

lemma main_together (A : D.Valid (1/10^70) r false (F 0))
    {ι : Type*} (C : Award D ι)
    (old : D.links.Together F x t)
    (ok : (C.new A).common D.links.metric (point R x) t) :
    D.links.Together (mainChange F A C).next x t := by
  intro i
  rcases show i = 0 ∨ i = 1 by omega with rfl | rfl
  · exact ok
  · exact old 1

lemma secondary_together (B : D.Valid (1/10^106) r true (F 1))
    {ι : Type*} (C : Award D ι)
    (old : D.links.Together F x t)
    (ok : (C.new B).common D.links.metric (point R x) t) :
    D.links.Together (secondaryChange F B C).next x t := by
  intro i
  rcases show i = 0 ∨ i = 1 by omega with rfl | rfl
  · exact old 0
  · exact ok

theorem increment_together (Z : D.Stage F r s M n) (σ : Bool)
    (old : D.links.Together F x t) :
    D.links.Together (increment F Z.A Z.B σ).next x t := by
  intro i y hy
  rw [increment_same]
  exact old i y hy

#print axioms Draw.every_map
#print axioms Draw.every_bind
#print axioms prepared_start
#print axioms Stage.exists_stage
#print axioms Stage.smaller
#print axioms Stage.unchanged
#print axioms Stage.advanced
#print axioms Stage.broad
#print axioms Stage.narrow
#print axioms Stage.main_legal
#print axioms Stage.secondary_legal
#print axioms main_together
#print axioms secondary_together
#print axioms increment_together

end Root.Contour
end GNRS.Column
