import Proofs.Combinatorics.GNRSColumnSeparationMain

/-!
# Arclength on band words

For the two extreme paths in `main-packing.tex` we need a single finite
word carrying mutually consistent times. A prefix length is attached to
each visit. Two visits have intrinsic distance at most their time
difference in absolute value. This also works on nonsimple paths or
paths with instantaneous switches. Projecting away the time after the
proof lets the packing argument choose any one time per representative.
-/

noncomputable section
namespace GNRS.Column.Root.Contour.Region
open SimpleGraph Separation.Packing

variable {V : Type*} {G : SimpleGraph V} {l : V → V → ℝ} {o : V}
  {R : Root G l o} {D : R.Contour} {I J : Set ℝ} {S : Region D I}
  {x y z : S.Point} {r a : ℝ}

/-- A vertical motion or one switch at a common height. -/
def step (x y : S.Point) : Prop :=
  x.col = y.col ∨ (x.ht = y.ht ∧ D.links.Switch x.col y.col x.ht)

theorem step.reverse (e : step x y) : step y x := by
  rcases e with h | ⟨h,k⟩
  · exact .inl h.symm
  · exact .inr ⟨h.symm,h ▸ D.links.reverse_switch k⟩

theorem step.zero (e : step x y) (diff : x.col ≠ y.col) : dist x y = 0 := by
  obtain ⟨eq,sw⟩ := e.resolve_left diff
  refine le_antisymm ?_ dist_nonneg
  change D.links.capped I x.col x.ht S.B y.col y.ht ≤ 0
  rw [← eq]
  exact ((Links.Travel.start x.mem).cross sw).bounds _

/-- The time attached to a representative is allowed to depend on
its visit. In particular an out-and-back excursion poses no problem. -/
structure Timed (J : Set ℝ) (x y : S.Point) (r : ℝ) where
  visit : S.Point → ℝ → Prop
  first : visit x 0
  last : visit y r
  range : ∀ u t, visit u t → u.ht ∈ J ∧ 0 ≤ t ∧ t ≤ r
  speed : ∀ u t v s, visit u t → visit v s → dist u v ≤ |t-s|
  path : Word step (fun u => ∃ t, visit u t) x y

namespace Timed

/-- Start with one visit at time zero. -/
def start (hx : x.ht ∈ J) : Timed J x x 0 where
  visit u t := u = x ∧ t = 0
  first := ⟨rfl,rfl⟩
  last := ⟨rfl,rfl⟩
  range := by rintro _ _ ⟨rfl,rfl⟩; exact ⟨hx,le_rfl,le_rfl⟩
  speed := by rintro _ _ _ _ ⟨rfl,rfl⟩ ⟨rfl,rfl⟩; simp
  path := ⟨⟨0,rfl,rfl⟩,.refl⟩

/-- Add one step of the specified cost. The triangle inequality
against the former last point proves the speed bound at the new visit. -/
def append (p : Timed J x y r) (hz : z.ht ∈ J) (e : step y z)
    (bound : dist y z ≤ a) : Timed J x z (r+a) := by
  have nn := dist_nonneg.trans bound
  have last (u : S.Point) (t : ℝ) (hu : p.visit u t) : dist u z ≤ |t-(r+a)| := by
    have near := p.speed u t y r hu p.last
    rw [abs_of_nonpos (sub_nonpos.mpr (p.range u t hu).2.2)] at near
    linarith only [near,bound,dist_triangle u y z,neg_le_abs (t-(r+a))]
  let V := fun u t => p.visit u t ∨ (u = z ∧ t = r+a)
  refine ⟨V,.inl p.first,.inr ⟨rfl,rfl⟩,?_,?_,?_⟩
  · rintro u t (h | ⟨rfl,rfl⟩)
    · obtain ⟨mem,lo,hi⟩ := p.range u t h
      exact ⟨mem,lo,hi.trans (le_add_of_nonneg_right nn)⟩
    · exact ⟨hz,add_nonneg (p.range y r p.last).2.1 nn,le_rfl⟩
  · rintro u t v s (h | ⟨rfl,rfl⟩) (k | ⟨rfl,rfl⟩)
    · exact p.speed u t v s h k
    · exact last u t h
    · rw [dist_comm,abs_sub_comm]
      exact last v s k
    · simp
  · have old : Word step (fun u => ∃ t, V u t) x y :=
      p.path.weaken (by rintro _ ⟨t,h⟩; exact ⟨t,.inl h⟩)
    exact ⟨old.1,old.2.tail ⟨old.finish,e,r+a,.inr ⟨rfl,rfl⟩⟩⟩

variable (p : Timed J x y r)
include p

/-- Every visit on a shortest path satisfies the endpoint equality
via two speed estimates. The inequality works on any path. -/
theorem geodesic : Word step (fun v => dist x v + dist v y ≤ r) x y := by
  refine p.path.weaken ?_
  rintro v ⟨t,hv⟩
  obtain ⟨_,lo,hi⟩ := p.range v t hv
  have pre := p.speed v t x 0 hv p.first
  have post := p.speed v t y r hv p.last
  rw [sub_zero,abs_of_nonneg lo,dist_comm] at pre
  rw [abs_of_nonpos (sub_nonpos.mpr hi)] at post
  linarith only [pre,post]

/-- Extract any occurrence of each visited representative. Times
retain their pairwise separation, since speed holds for every choice. -/
theorem forget :
    ∃ (P : S.Point → Prop) (time : S.Point → ℝ), Word step P x y ∧
      (∀ u, P u → u.ht ∈ J ∧ 0 ≤ time u ∧ time u ≤ r) ∧
      (∀ u v, P u → P v → dist u v ≤ |time u - time v|) := by
  classical
  let P u := ∃ t, p.visit u t
  let time (u) := if h : P u then h.choose else 0
  have select (u) (h : P u) : p.visit u (time u) := by
    rw [show time u = h.choose from dite_eq_left h]
    exact h.choose_spec
  exact ⟨P,time,p.path,fun u h => p.range _ _ (select u h),
    fun u v h k => p.speed _ _ _ _ (select u h) (select v k)⟩

end Timed

/-- Equip a travel in J with times, measuring pairwise distances using
the possibly larger band I. -/
theorem timed (sub : J ⊆ I) (p : D.links.Travel J x.col x.ht y.col y.ht r) :
    Nonempty (Timed J x y r) := by
  obtain ⟨i,s,hs⟩ := x
  obtain ⟨j,t,ht⟩ := y
  change D.links.Travel J i s j t r at p
  induction p with
  | start h => exact ⟨.start h⟩
  | @vertical j t u r p hu ih =>
    obtain ⟨prior⟩ := ih (sub p.finish)
    have q := Links.Travel.vertical (D := D.links) (a := j) (.start (sub p.finish)) ht
    exact ⟨prior.append hu (.inl rfl) ((q.bounds S.B).trans_eq (zero_add _))⟩
  | @cross j k t r p sw ih =>
    obtain ⟨prior⟩ := ih ht
    have q := Links.Travel.cross (D := D.links) (.start ht) sw
    have last := prior.append (z := ⟨k,t,ht⟩) p.finish (.inr ⟨rfl,sw⟩) (q.bounds S.B)
    rw [add_zero] at last
    exact ⟨last⟩

/-- Produce a whole descending word in the original metric from the
alternative in the main update. -/
theorem Descends.word {s : S.Point → ℝ} (p : Descends r s x) :
    ∃ z : S.Point, r/100000 ≤ dist x z ∧ dist x z ≤ r/50 ∧
      s z ≤ s x - dist x z + r/10^24 ∧
      Word step (fun v => dist x v + dist v z ≤ dist x z) x z := by
  obtain ⟨z,l,u,fall,path⟩ := p
  obtain ⟨t⟩ := timed (x := x) (y := z) (Set.Subset.refl _) path
  exact ⟨z,l,u,fall,t.geodesic⟩

#print axioms step.reverse
#print axioms step.zero
#print axioms Timed.start
#print axioms Timed.append
#print axioms Timed.geodesic
#print axioms Timed.forget
#print axioms timed
#print axioms Descends.word

end GNRS.Column.Root.Contour.Region
