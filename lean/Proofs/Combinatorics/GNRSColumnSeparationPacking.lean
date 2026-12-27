import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Restricted packing of the surviving planar seed groups

See the pinned `main-packing.tex`, lines 303–497, and `geometry.tex`,
lines 154–233. We use the broad-band intrinsic pseudometric on column
representatives, so that different representatives of the same switch
are allowed. Only distances below two are used. To include partners in
different broad components one may take the maximum of the broad distance
capped at two and the absolute difference of old field values. Both terms
obey the triangle inequality, and old field differences are dominated by
finite broad distances. The linear numbering cuts the circular order at the old
distance source, given index zero. A low sublevel path to zero therefore
rules out **any** low index inside a chord between high indices.

The hypotheses below are local to the ball. We deduce the two extreme
paths, the barrier argument for skipped columns and the numerical bound.
`GNRSColumnGeometrySurviving` applies this estimate before thinning the
actual proposals. The shared old chart at the point of incidence makes
one comparison field valid for the entire family.
-/

noncomputable section
namespace GNRS.Column.Separation.Packing
open Relation Finset

variable {X : Type*} {W : Type*}

/-- A finite word of steps subject to an arbitrary constraint on every
visited point. Include the start explicitly for a zero-step word. -/
def Word (E : X → X → Prop) (P : X → Prop) (x y : X) : Prop :=
  P x ∧ ReflTransGen (fun u v => P u ∧ E u v ∧ P v) x y

namespace Word
variable {E : X → X → Prop} {P : X → Prop} {x y : X}

/-- The endpoint still satisfies the constraint. -/
lemma finish (h : Word E P x y) : P y := by
  obtain ⟨hx, travel⟩ := h
  cases travel with
  | refl => exact hx
  | tail _ step => exact step.2.2

/-- A change of side along the word has a witnessing step. -/
lemma exit (h : Word E P x y) (A : X → Prop) (hx : A x) (hy : ¬ A y) :
    ∃ u v, P u ∧ P v ∧ E u v ∧ A u ∧ ¬ A v := by
  obtain ⟨_, travel⟩ := h
  induction travel with
  | refl => exact (hy hx).elim
  | @tail u v _ step ih =>
    by_cases hu : A u
    · exact ⟨u, v, step.1, step.2.2, step.2.1, hu, hy⟩
    · exact ih hu

/-- A prescribed index between the endpoint indices is either visited
or strictly skipped. In both cases we obtain actual points of the word. -/
lemma skip (h : Word E P x y) (symm : ∀ a b, E a b → E b a) (col : X → ℕ) (i : ℕ)
    (between : col x ≤ i ∧ i ≤ col y ∨ col y ≤ i ∧ i ≤ col x) :
    (∃ u, P u ∧ col u = i) ∨
    ∃ u v, P u ∧ P v ∧ E u v ∧ col u < i ∧ i < col v := by
  by_cases visit : ∃ u, P u ∧ col u = i
  · exact .inl visit
  right
  have ne (u : X) (hu : P u) : col u ≠ i := fun he => visit ⟨u, hu, he⟩
  have nx := ne x h.1
  have ny := ne y h.finish
  rcases between with he | he
  · obtain ⟨u,v,hu,hv,e,l,r⟩ := h.exit (fun a => col a < i) (by omega) (by omega)
    exact ⟨u,v,hu,hv,e,l,lt_of_le_of_ne (not_lt.mp r) (ne v hv).symm⟩
  · obtain ⟨u,v,hu,hv,e,l,r⟩ := h.exit (fun a => i < col a) (by omega) (by omega)
    exact ⟨v,u,hv,hu,symm _ _ e,lt_of_le_of_ne (not_lt.mp r) (ne v hv),l⟩

end Word

/-- Two links cannot have their four endpoints in alternating order.
Allow stationary steps, since a column path can move vertically. -/
def Noncrossing (link : ℕ → ℕ → Prop) : Prop :=
  ∀ a b u v, link a b → link u v → a < u → u < b → ¬ (v < a ∨ b < v)

/-- A word leaving a chord's strict interior must hit one of its ends.
This argument works for a word of points as well as a word of indices. -/
theorem chord {link : ℕ → ℕ → Prop} (nc : Noncrossing link)
    {E : X → X → Prop} {P : X → Prop} {x y : X} {a b : ℕ} (col : X → ℕ)
    (links : ∀ u v, E u v → link (col u) (col v)) (e : link a b)
    (h : Word E P x y) (inside : a < col x ∧ col x < b)
    (outside : ¬ (a < col y ∧ col y < b)) :
    ∃ v, P v ∧ (col v = a ∨ col v = b) := by
  obtain ⟨u,v,_,hv,step,hu,out⟩ := h.exit (fun t => a < col t ∧ col t < b) inside outside
  have cut := nc _ _ _ _ e (links u v step) hu.1 hu.2
  exact ⟨v, hv, by omega⟩

/-- If a low column lay under a chord with both ends high, its sublevel
path to the source would pass through a higher column. Cutting at zero
takes care of the circular gap containing the center. -/
theorem no_low {link : ℕ → ℕ → Prop} (nc : Noncrossing link) {q : ℕ → ℝ}
    {a b i : ℕ} (e : link a b) (low : Word link (fun k => q k ≤ q i) i 0)
    (left : q i < q a) (right : q i < q b) : ¬ (a < i ∧ i < b) := by
  intro inside
  obtain ⟨v,hv,eq⟩ := chord nc id (fun _ _ h => h) e low inside
    (by simp)
  rcases eq with he | he
  · exact left.not_ge (he ▸ hv)
  · exact right.not_ge (he ▸ hv)

variable [PseudoMetricSpace X]

/-- A shortest descending word in the broad band. The endpoint drop and
the endpoint distance suffice to control all intermediate visits. -/
def Descent (E : X → X → Prop) (s : X → ℝ) (x : X) : Prop :=
  ∃ y, 1 / 100000 ≤ dist x y ∧ dist x y ≤ 1 / 50 ∧
    s y ≤ s x - dist x y + 1 / 10^24 ∧
    Word E (fun v => dist x v + dist v y ≤ dist x y) x y

/-- Data for one representative from each surviving group in one ball.
Here X consists of broad-band points with a chosen column representative,
and W indexes the groups. The path times use the narrow-band arclength.
The numerical bounds use R = 10⁻⁸ and g = 10⁻¹⁴. For vertical transfers we
round the upper bound on a₁ up to 10⁻²⁰. -/
structure Ball (X W : Type*) [PseudoMetricSpace X] where
  /-- Cut the cyclic numbering at the distance source. -/
  col : X → ℕ
  /-- The full column graph, with stationary steps allowed. -/
  link : ℕ → ℕ → Prop
  order : Noncrossing link
  /-- Broad-band vertical moves or switches. -/
  step : X → X → Prop
  symm : ∀ u v, step u v → step v u
  links : ∀ u v, step u v → link (col u) (col v)
  switch : ∀ u v, step u v → col u ≠ col v → dist u v = 0
  vertical : ∀ u v, col u = col v → dist u v ≤ 1 / 10^20
  /-- The old comparison field and its profile at the reference height. -/
  s : X → ℝ
  q : ℕ → ℝ
  lip : ∀ u v, s u - s v ≤ dist u v
  transfer : ∀ u, |s u - q (col u)| ≤ 1 / 10^20
  /-- A shortest path at reference height projects to a sublevel path. -/
  sublevel : ∀ u, Word link (fun k => q k ≤ q (col u)) (col u) 0
  /-- Each seed retains a witness partner, including both descending words. -/
  x : W → X
  y : W → X
  far : ∀ w, 1 ≤ dist (x w) (y w)
  cutoff : ∀ w, s (y w) ≤ s (x w) + 1 / 10^27
  ray : ∀ w, Descent step s (x w)
  otherRay : ∀ w, Descent step s (y w)
  /-- Distinct padded cells have separation at least 0.01g. -/
  padded : ∀ w t, w ≠ t → 1 / 10^16 ≤ dist (x w) (x t)
  /-- Narrow-band shortest words from the center. -/
  z : X
  path : W → X → Prop
  travel : ∀ w, Word step (path w) z (x w)
  time : W → X → ℝ
  range : ∀ w u, path w u → 0 ≤ time w u ∧ time w u ≤ 4 / 10^8
  speed : ∀ w u v, path w u → path w v → dist u v ≤ |time w u - time w v|
  /-- The witness survived the low-tip exclusion test. Index zero is
  strictly outside the chord and one representative is strictly inside,
  so this is tested only on non-neighbor switches. -/
  noDrop : ∀ w t u v, path t u → path t v → step u v →
    0 < col u → col u < col (x w) → col (x w) < col v →
    (col (y w) < col u ∨ col v < col (y w)) → dist (x w) u ≤ 1 →
    s (x w) - 1 / 10^20 ≤ s u

namespace Ball
variable (B : Ball X W)

/-- Every visited point is within 4R of the center in the broad band. -/
lemma short {t : W} {v : X} (hv : B.path t v) : dist B.z v ≤ 4 / 10^8 := by
  have hz := (B.travel t).1
  obtain ⟨l,r⟩ := B.range t v hv
  obtain ⟨l',r'⟩ := B.range t B.z hz
  exact (B.speed t _ _ hz hv).trans (abs_le.mpr ⟨by linarith, by linarith⟩)

/-- Either descent ends strictly lower in the profile than every point
of every center-to-seed path. The strict gap is uniform in the group. -/
lemma lower_endpoint (w : W) {a e u : X} {t : W}
    (ha : B.s a ≤ B.s (B.x w) + 1 / 10^27) (hu : B.path t u)
    (len : 1 / 100000 ≤ dist a e) (fall : B.s e ≤ B.s a - dist a e + 1 / 10^24) :
    B.q (B.col e) < B.q (B.col u) := by
  have close := dist_triangle_left (B.x w) u B.z
  linarith only [ha, len, fall, close, B.short hu, B.short (B.travel w).finish,
    B.lip (B.x w) u, (abs_le.mp (B.transfer e)).1, (abs_le.mp (B.transfer u)).2]

/-- A descent starting inside a skipped interval must hit one of the
switch columns. We also retain the drop accumulated at the hit. -/
lemma descent_hit (w : W) {a u v : X} {t : W}
    (ha : B.s a ≤ B.s (B.x w) + 1 / 10^27) (ray : Descent B.step B.s a)
    (hu : B.path t u) (hv : B.path t v) (step : B.step u v)
    (inside : B.col u < B.col a ∧ B.col a < B.col v) :
    ∃ h, (B.col h = B.col u ∨ B.col h = B.col v) ∧ dist a h ≤ 1 / 50 ∧
      B.s h ≤ B.s a - dist a h + 1 / 10^24 := by
  obtain ⟨e,lo,hi,fall,path⟩ := ray
  have link := B.links u v step
  have outside := no_low B.order link (B.sublevel e)
    (B.lower_endpoint w ha hu lo fall) (B.lower_endpoint w ha hv lo fall)
  obtain ⟨h,straight,hit⟩ := chord B.order B.col B.links link path inside outside
  exact ⟨h, hit, by linarith only [straight, hi, dist_nonneg (x := h) (y := e)],
    by linarith only [straight, fall, B.lip h e]⟩

/-- A vertical move to either endpoint of a switch reaches its tip. -/
lemma to_tip {u v h : X} (sw : dist u v = 0)
    (hit : B.col h = B.col u ∨ B.col h = B.col v) : dist h u ≤ 1 / 10^20 := by
  rcases hit with l | r
  · exact B.vertical h u l
  · linarith only [dist_triangle_right h u v, sw, B.vertical h v r]

/-- If the partner were inside the chord or on one endpoint, its
descending path would give a shortcut to the seed of length less than
one. Consequently this chord is a legitimate barrier for the pair. -/
lemma partner_outside (w : W) {t : W} {u v : X}
    (hu : B.path t u) (hv : B.path t v) (step : B.step u v)
    (sw : dist u v = 0) (near : dist (B.x w) u ≤ 8 / 10^8) :
    B.col (B.y w) < B.col u ∨ B.col v < B.col (B.y w) := by
  by_contra bad
  have touch : ∃ h, (B.col h = B.col u ∨ B.col h = B.col v) ∧ dist (B.y w) h ≤ 1 / 50 := by
    by_cases endpoint : B.col (B.y w) = B.col u ∨ B.col (B.y w) = B.col v
    · exact ⟨B.y w, endpoint, by rw [dist_self]; norm_num⟩
    obtain ⟨h,hit,short,_⟩ := B.descent_hit w (B.cutoff w) (B.otherRay w) hu hv step (by omega)
    exact ⟨h,hit,short⟩
  obtain ⟨h,hit,short⟩ := touch
  have close := B.to_tip sw hit
  linarith only [dist_triangle_right (B.x w) (B.y w) u, near, B.far w,
    dist_triangle (B.y w) h u, short, close]

/-- A skipped seed must get to the tip quickly. Its descent loses
essentially one unit of field per unit distance, but the low-tip test
prevents a significant loss before touching a switch column. -/
lemma skipped (w : W) {t : W} {u v : X} (hu : B.path t u) (hv : B.path t v)
    (step : B.step u v) (left : B.col u < B.col (B.x w)) (right : B.col (B.x w) < B.col v) :
    dist (B.x w) u ≤ 4 / 10^20 := by
  have sw := B.switch u v step (left.trans right).ne
  have near : dist (B.x w) u ≤ 8 / 10^8 := by
    linarith only [dist_triangle_left (B.x w) u B.z, B.short hu, B.short (B.travel w).finish]
  have out := B.partner_outside w hu hv step sw near
  -- One low endpoint also ensures the chord does not touch the index
  -- at which we cut the circle.
  have self : B.s (B.x w) ≤ B.s (B.x w) + 1 / 10^27 := by linarith
  have positive : 0 < B.col u := by
    obtain ⟨e,len,_,fall,_⟩ := B.ray w
    have strict := B.lower_endpoint w self hu len fall
    have low := (B.sublevel e).finish
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h] at strict
    exact strict.not_ge low
  have safe := B.noDrop w t u v hu hv step positive left right out (by linarith only [near])
  obtain ⟨h,hit,_,loss⟩ := B.descent_hit w self (B.ray w) hu hv step ⟨left,right⟩
  have close := B.to_tip sw hit
  rw [dist_comm] at close
  linarith only [loss, safe, close, B.lip u h, dist_triangle_right (B.x w) u h]

/-- The paths to the extreme seeds cover every chosen representative
up to the error from a skipped column. -/
theorem two_paths [Fintype W] [Nonempty W] :
    ∃ side : Bool → W, ∀ w : W,
      ∃ (i : Bool) (u : X), B.path (side i) u ∧ dist (B.x w) u ≤ 4 / 10^20 := by
  obtain ⟨l,_,left⟩ := univ.exists_min_image (fun w => B.col (B.x w)) univ_nonempty
  obtain ⟨r,_,right⟩ := univ.exists_max_image (fun w => B.col (B.x w)) univ_nonempty
  let side := fun i : Bool => if i then r else l
  refine ⟨side, ?_⟩
  intro w
  have between : ∃ i : Bool,
      B.col B.z ≤ B.col (B.x w) ∧ B.col (B.x w) ≤ B.col (B.x (side i)) ∨
      B.col (B.x (side i)) ≤ B.col (B.x w) ∧ B.col (B.x w) ≤ B.col B.z := by
    rcases le_total (B.col B.z) (B.col (B.x w)) with h | h
    · exact ⟨true, .inl ⟨h,right w (mem_univ _)⟩⟩
    · exact ⟨false, .inr ⟨left w (mem_univ _),h⟩⟩
  obtain ⟨i,hi⟩ := between
  rcases (B.travel (side i)).skip B.symm B.col (B.col (B.x w)) hi with
    ⟨u,hu,eq⟩ | ⟨u,v,hu,hv,e,a,b⟩
  · exact ⟨i,u,hu,by linarith only [B.vertical _ _ eq.symm]⟩
  · exact ⟨i,u,hu,B.skipped w hu hv e a b⟩

/-- The interval [0,4R] has 800000001 slots of width 0.005g if we include
the last endpoint. Multiplication by an integer avoids rounding estimates. -/
def slot (a : ℝ) (ha : 0 ≤ a) (h : a ≤ 4 / 10^8) : Fin 800000001 :=
  ⟨⌊a * (2 * 10^16)⌋₊, (Nat.floor_lt (by positivity)).mpr (by norm_num; linarith)⟩

/-- Times in the same slot differ by strictly less than half the padding. -/
lemma slot_close {a b : ℝ} {ha : 0 ≤ a} {ha' : a ≤ 4 / 10^8}
    {hb : 0 ≤ b} {hb' : b ≤ 4 / 10^8} (h : slot a ha ha' = slot b hb hb') :
    |a - b| < 1 / (2 * 10^16) := by
  have e : ⌊a * (2 * 10^16)⌋₊ = ⌊b * (2 * 10^16)⌋₊ := congrArg Fin.val h
  obtain ⟨l,r⟩ := (Nat.floor_eq_iff (by positivity)).mp e
  have l' := Nat.floor_le (by positivity : 0 ≤ b * (2 * 10^16))
  have r' := Nat.lt_floor_add_one (b * (2 * 10^16))
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

include B in
/-- Restricted packing with the numerical values of R and g in
`scale-setup.tex`. One slot on each path can host at most one group,
including when the ball contains zero or one group. -/
theorem bound [Fintype W] : Fintype.card W ≤ 1600000002 := by
  classical
  cases isEmpty_or_nonempty W with
  | inl empty => simp
  | inr ne =>
    obtain ⟨side,cover⟩ := B.two_paths
    choose i v hv near using cover
    let a (w : W) := B.time (side (i w)) (v w)
    have h (w : W) : 0 ≤ a w ∧ a w ≤ 4 / 10^8 := B.range _ _ (hv w)
    let f (w : W) := (i w, slot (a w) (h w).1 (h w).2)
    have inj : Function.Injective f := by
      intro w t eq
      obtain ⟨ei,es⟩ := Prod.mk.inj eq
      have close := slot_close es
      unfold a at close
      rw [ei] at close
      have hw := hv w
      rw [ei] at hw
      have speed := B.speed _ _ _ hw (hv t)
      by_contra diff
      have ht := near t
      rw [dist_comm] at ht
      linarith only [close, speed, B.padded w t diff, near w, ht,
        dist_triangle4 (B.x w) (v w) (v t) (B.x t)]
    have card := Fintype.card_le_of_injective f inj
    rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] at card
    exact card

end Ball

#print axioms Word.finish
#print axioms Word.exit
#print axioms Word.skip
#print axioms chord
#print axioms no_low
#print axioms Ball.short
#print axioms Ball.lower_endpoint
#print axioms Ball.descent_hit
#print axioms Ball.to_tip
#print axioms Ball.partner_outside
#print axioms Ball.skipped
#print axioms Ball.two_paths
#print axioms Ball.slot_close
#print axioms Ball.bound

end GNRS.Column.Separation.Packing
