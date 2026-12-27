import Proofs.Combinatorics.GNRSColumnSeparationOverlap

/-!
# Excursions on disjoint column paths force opposite arcs

This file treats the central strip in `ord:two-side` of the pinned
`ordered.tex`. Profile values are measured relative to s(x) in units of
10⁻³ R. The jump at a switch in a band of width at most 10⁻⁶ R is then
less than one unit. Use the narrower strip [-150,150] in these units.
We trim **finite words** before the first exit in place of continuous
path reparametrization. The subsequent tests use just their columns.
-/

noncomputable section
namespace GNRS.Column.Separation.Ordered
open Packing

variable {E link : ℕ → ℕ → Prop} {P Q : ℕ → Prop} {q : ℕ → ℝ} {peak x y : ℕ}

/-- Short paths from one center to low and high points, encoded by a
connected set P containing the center and both endpoints. -/
structure Excursion (E : ℕ → ℕ → Prop) (q : ℕ → ℝ) (P : ℕ → Prop) (x : ℕ) : Prop where
  joined : Joined E P
  center : P x
  start : |q x| ≤ 2
  low : ∃ i, P i ∧ q i < -390
  high : ∃ i, P i ∧ 390 < q i

/-- Properties of the narrow-band graph after ruling out a crosslink
whose field-height point lies in the rectangle around the two centers. -/
structure Strip (E : ℕ → ℕ → Prop) (peak : ℕ) (q : ℕ → ℝ) : Prop where
  symm : ∀ i j, E i j → E j i
  jump : ∀ i j, E i j → q j - q i ≤ 1
  same : ∀ i j, E i j → |q i| ≤ 150 → |q j| ≤ 150 → side peak i = side peak j

namespace Strip
variable (S : Strip E peak q)

include S in
/-- A connected word inside the strip remains entirely on one side. -/
lemma fixed {a b : ℕ} (path : Word E (fun i => P i ∧ |q i| ≤ 150) a b) :
    Word E (fun i => P i ∧ side peak i = side peak a) a b := by
  obtain ⟨ha,word⟩ := path
  induction word with
  | refl => exact ⟨⟨ha.1,rfl⟩,.refl⟩
  | @tail u v _ step ih =>
    have eq := S.same u v step.2.1 step.1.2 step.2.2.2
    exact ⟨ih.1,ih.2.tail ⟨ih.finish,step.2.1,step.2.2.1,eq.symm.trans ih.finish.2⟩⟩

include S in
/-- Stop a low-to-high word at its first upper exit, then reverse and
stop just before the first lower exit. This gives a traversal of the
whole central range on a single arc. -/
lemma full (A : Excursion E q P x) : ∃ s, Sweep E peak q P s (-140) 140 := by
  obtain ⟨l,pl,lo⟩ := A.low
  obtain ⟨h,ph,hi⟩ := A.high
  obtain ⟨u,v,up,step,above⟩ := (A.joined l h pl ph).stop (fun i => q i ≤ 150)
    (by linarith) (by linarith)
  have high : 140 ≤ q u := by linarith [S.jump u v step]
  obtain ⟨a,b,down,e,below⟩ := (up.reverse S.symm).stop (fun i => -150 ≤ q i)
    (by linarith) (by linarith)
  have low : q a ≤ -140 := by linarith [S.jump b a (S.symm _ _ e)]
  have inside : Word E (fun i => P i ∧ |q i| ≤ 150) a u :=
    (down.reverse S.symm).weaken (fun i r => ⟨r.1.1,abs_le.mpr ⟨r.2,r.1.2⟩⟩)
  exact ⟨_,a,u,S.fixed inside,low,high⟩

include S in
/-- An initial prefix stays on the center's own arc. It crosses one
of the two shorter test intervals before it can leave the strip. -/
lemma initial (A : Excursion E q P x) :
    Sweep E peak q P (side peak x) (-140) (-10) ∨
    Sweep E peak q P (side peak x) 10 140 := by
  obtain ⟨h,ph,hi⟩ := A.high
  have start := A.start
  obtain ⟨u,v,path,step,out⟩ := (A.joined x h A.center ph).stop (fun i => |q i| ≤ 150)
    (by linarith) (by linarith [le_abs_self (q h)])
  have fixed := S.fixed path
  rw [abs_le] at out
  obtain ⟨l,r⟩ := abs_le.mp start
  rcases lt_or_ge (q v) (-150) with low | high
  · exact .inl ⟨u,x,fixed.reverse S.symm,by linarith [S.jump v u (S.symm _ _ step)],by linarith⟩
  · have upper := (not_and.mp out) high
    exact .inr ⟨x,u,fixed,by linarith,by linarith [S.jump u v step]⟩

include S in
/-- A full traversal by the first center forces the second center's own
arc to differ from the arc carrying that traversal. -/
lemma different (nc : Noncrossing link) (links : ∀ i j, E i j → link i j)
    (mono : Profile peak q) (apart : ∀ i, P i → Q i → False)
    (A : Excursion E q P x) (B : Excursion E q Q y) {s : Bool}
    (full : Sweep E peak q P s (-140) 140) : side peak y ≠ s := by
  rintro rfl
  obtain ⟨a,b,path,lo,hi⟩ := full
  rcases S.initial B with low | high
  · exact overlap nc S.symm links apart A.joined B.joined mono zero_le_one S.jump
      (by norm_num : (4 : ℝ) * 1 < -10 - -140) ⟨a,b,path,lo,by linarith⟩ low
  · exact overlap nc S.symm links apart A.joined B.joined mono zero_le_one S.jump
      (by norm_num : (4 : ℝ) * 1 < 140 - 10) ⟨a,b,path,by linarith,hi⟩ high

include S in
/-- There are just two arcs. The two full sweeps must use opposite arcs,
and each center must avoid the other center's sweep. -/
theorem opposite (nc : Noncrossing link) (links : ∀ i j, E i j → link i j)
    (mono : Profile peak q) (apart : ∀ i, P i → Q i → False)
    (A : Excursion E q P x) (B : Excursion E q Q y) : side peak x ≠ side peak y := by
  obtain ⟨s,fullA⟩ := S.full A
  obtain ⟨t,fullB⟩ := S.full B
  have diff : s ≠ t := by
    rintro rfl
    exact overlap nc S.symm links apart A.joined B.joined mono zero_le_one S.jump
      (by norm_num : (4 : ℝ) * 1 < 140 - -140) fullA fullB
  have l := S.different nc links mono apart A B fullA
  have r := S.different nc links mono (fun i h k => apart i k h) B A fullB
  cases s <;> cases t <;> cases a : side peak x <;> cases b : side peak y <;> simp_all

end Strip

/-- In a profile at a nearby height, a link across the two arcs
with value close to the centers would have to meet each excursion.
Here 80 units is the height-transfer allowance 4 · 0.02R. -/
lemma encounter (nc : Noncrossing link) (links : ∀ i j, E i j → link i j)
    (A : Excursion E q P x) {f : ℕ → ℝ} (mono : Profile peak f)
    (transfer : ∀ i, |q i - f i| ≤ 80) {a b : ℕ}
    (edge : link a b) (left : a < peak) (right : peak ≤ b)
    (same : f a = f b) (near : |f a| ≤ 200) : P a ∨ P b := by
  obtain ⟨l,pl,lo⟩ := A.low
  obtain ⟨h,ph,hi⟩ := A.high
  obtain ⟨bl,bu⟩ := abs_le.mp near
  have small : f l < f a := by linarith only [lo,bl,(abs_le.mp (transfer l)).1]
  have large : f a < f h := by linarith only [hi,bu,(abs_le.mp (transfer h)).2]
  have inside : a < h ∧ h < b := by
    constructor
    · exact lt_of_not_ge fun ha => large.not_ge (mono.up h a ha left.le)
    · exact lt_of_not_ge fun hb => large.not_ge ((mono.down b h right hb).trans_eq same.symm)
  have outside : ¬ (a < l ∧ l < b) := by
    rintro ⟨l₁,l₂⟩
    rcases le_total l peak with k|k
    · exact small.not_ge (mono.up a l l₁.le k)
    · exact small.not_ge (same.le.trans (mono.down l b k l₂.le))
  obtain ⟨v,pv,hit⟩ := chord nc id links edge (A.joined h l ph pl) inside outside
  simp only [id] at hit
  rcases hit with rfl|rfl
  · exact .inl pv
  · exact .inr pv

/-- Disjoint excursions with no short link between them cannot change
arcs inside the strip. At a narrow switch the switch-height profile
is within one unit of the reference profile. -/
theorem strip_of_profiles (nc : Noncrossing link) (symm : ∀ i j, E i j → E j i)
    (links : ∀ i j, E i j → link i j)
    (apart : ∀ i, P i → Q i → False) (far : ∀ i j, P i → Q j → ¬ E i j)
    (A : Excursion E q P x) (B : Excursion E q Q y)
    (profiles : ∀ i j, E i j → ∃ f, Profile peak f ∧
      (∀ k, |q k - f k| ≤ 1 / 2) ∧ f i = f j) : Strip E peak q := by
  have no (a b : ℕ) (e : E a b) (h : |q a| ≤ 150) (l : a < peak) (r : peak ≤ b) : False := by
    obtain ⟨f,mono,close,eq⟩ := profiles a b e
    have near : |f a| ≤ 200 := by
      obtain ⟨hl,hu⟩ := abs_le.mp h
      obtain ⟨sl,su⟩ := abs_le.mp (close a)
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    have transfer (i) : |q i - f i| ≤ 80 := by linarith [close i]
    rcases encounter nc links A mono transfer (links _ _ e) l r eq near with pa|pb <;>
      rcases encounter nc links B mono transfer (links _ _ e) l r eq near with qa|qb
    · exact apart a pa qa
    · exact far a b pa qb e
    · exact far b a pb qa (symm _ _ e)
    · exact apart b pb qb
  refine ⟨symm,?_,?_⟩
  · intro i j e
    obtain ⟨f,_,close,eq⟩ := profiles i j e
    linarith only [eq,(abs_le.mp (close i)).1,(abs_le.mp (close j)).2]
  · intro i j e hi hj
    simp only [side,decide_eq_decide]
    exact ⟨fun l => lt_of_not_ge (no i j e hi l),
      fun l => lt_of_not_ge (no j i (symm i j e) hj l)⟩

#print axioms encounter
#print axioms strip_of_profiles
#print axioms Strip.fixed
#print axioms Strip.full
#print axioms Strip.initial
#print axioms Strip.different
#print axioms Strip.opposite

end GNRS.Column.Separation.Ordered
