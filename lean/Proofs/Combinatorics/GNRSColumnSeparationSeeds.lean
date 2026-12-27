import Proofs.Combinatorics.GNRSColumnSeparationProfile

/-!
# Packing surviving seeds on the contour

Apply `Separation.Packing.Ball.bound` to actual points of the broad
band, using their intrinsic pseudodistance divided by the scale. The
seed test only excludes low tips that supply a genuine barrier for the
original pair. The contour lemmas prove that a switch skipping a seed
with its partner outside is such a tip. The narrow paths are arbitrary
witnesses of ball membership. The bound does not require their choice
to be unique or canonical.

The constants are those of `scale-setup.tex` and `main-packing.tex`,
lines 303–497 of the pinned planar proof.
-/

noncomputable section
namespace GNRS.Column.Root.Contour.Region
open SimpleGraph Separation.Packing

variable {V W : Type*} {G : SimpleGraph V} {l : V → V → ℝ} {o : V}
  {R : Root G l o} {D : R.Contour} {I J : Set ℝ} {S : Region D I}
  {P : S.Old} {x y z : S.Point} {r : ℝ}

/-- The same tip separates the two vertex representatives in the
opposite order. Here the exterior arc is the side being exited. -/
theorem skipped_reverse [Fintype V] {a i j : R.Index} {t : ℝ} {x y : V}
    (sw : D.links.Switch i j t)
    (left : D.code a i < D.code a (.inl x)) (right : D.code a (.inl x) < D.code a j)
    (out : D.code a (.inl y) < D.code a i ∨ D.code a j < D.code a (.inl y)) :
    D.links.Barrier y x (i,t) := by
  obtain ⟨rfl,rfl⟩ := D.skipped_tip a sw left right out
  refine ⟨fun u => D.code a u < D.code a i ∨ D.code a (R.mate i) < D.code a u,
    out, by dsimp; omega,?_⟩
  intro u v s sv hu hv
  have ban := D.coded_order a Set.univ _ _ _ _ (D.coded_switch a sw)
    (D.coded_switch a (D.links.reverse_switch sv))
  have corner : D.code a v = D.code a i ∨ D.code a v = D.code a (R.mate i) := by omega
  have ht := (D.links.switch_bound (D.links.reverse_switch sv)).2
  rcases corner.imp (fun h => D.code_inj a h) (fun h => D.code_inj a h) with rfl|rfl
  · exact ⟨ht,.inl rfl⟩
  rw [R.top_mate] at ht
  exact ⟨ht,.inr (D.links.reverse_switch sw)⟩

/-- The tests on the original pair, after removing pairs which already
succeed via the old-field cutoff, main raise or a low separating tip. -/
structure Seed (P : S.Old) (J : Set ℝ) (r : ℝ) (x y : S.Point) : Prop where
  far : r ≤ D.links.metric (point x) (point y)
  cutoff : P.field y ≤ P.field x + r/10^27
  descending : Descends r P.field x
  partner : Descends r P.field y
  survives : ∃ v w : V, x.col = .inl v ∧ y.col = .inl w ∧
    ∀ u : S.Point, u.ht ∈ J → D.links.Barrier v w (point u) → D.links.Barrier w v (point u) →
      D.links.metric (point x) (point u) ≤ r → P.field x - r/10^20 ≤ P.field u

/-- Choose exactly one representative in each group meeting the
specified narrow ball. Here a group is represented by a padded cell
in the common broad component and common old chart. -/
structure Selection (P : S.Old) (J : Set ℝ) (r : ℝ) (z : S.Point) (W : Type*) where
  x : W → S.Point
  y : W → S.Point
  test : ∀ w, Seed P J r (x w) (y w)
  layer : W → ℝ
  interior : ∀ w, S.padded (layer w) (r/10^14) (r/10^14/50) (x w).col
  distinct : ∀ w t, w ≠ t → (x t).col ∉ S.cell (layer w) (r/10^14) (x w).col
  nearby : ∀ w, ∃ a ≤ 4*r/10^8, D.links.Travel J z.col z.ht (x w).col (x w).ht a

/-- All metric inequalities below are reduced to unit scale on
a separate copy of the representatives. -/
structure UnitBand (S : Region D I) (hr : 0 < r) where
  val : S.Point

namespace UnitBand
variable {hr : 0 < r}

instance : PseudoMetricSpace (UnitBand S hr) where
  dist x y := dist x.val y.val / r
  dist_self x := by simp
  dist_comm x y := by rw [dist_comm]
  dist_triangle x y z := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (dist_triangle ..) hr.le

lemma scaled (u v : UnitBand S hr) : dist u v = dist u.val v.val / r := rfl

/-- The exact descending prefix predicate also survives the change of
units. -/
theorem descent (hr : 0 < r) (p : Descends r P.field x) :
    Descent (fun u v : UnitBand S hr => step u.val v.val)
      (fun u => P.field u.val / r) ⟨x⟩ := by
  obtain ⟨y,lo,hi,fall,path⟩ := p.word
  refine ⟨⟨y⟩,(le_div_iff₀ hr).mpr ?_,(div_le_iff₀ hr).mpr ?_,?_,?_⟩
  · dsimp
    linarith only [lo]
  · dsimp
    linarith only [hi]
  · change P.field y / r ≤ P.field x / r - dist x y / r + 1/10^24
    rw [← sub_div,← sub_le_iff_le_add',← sub_div,div_le_iff₀ hr]
    linarith only [fall]
  · refine path.map (fun u => (⟨u⟩ : UnitBand S hr)) (fun _ _ e => e) ?_
    intro u hu
    rw [scaled,scaled,scaled,← add_div]
    exact div_le_div_of_nonneg_right hu hr.le

end UnitBand

namespace Selection
variable (L : Selection P J r z W)

/-- Interior margins force the packing separation between chosen
groups, regardless of their broad-band distances to their own partners. -/
lemma spaced (hr : 0 < r) (thin : S.a ≤ r/10^20) (room : r < S.B)
    (w t : W) (ne : w ≠ t) : r/10^16 ≤ dist (L.x w) (L.x t) := by
  have pad := (L.interior w).margin (by linarith only [thin,hr])
  have h := pad.separated (x := L.x w) (y := L.x t)
    (by linarith only [room,hr]) (L.distinct w t ne)
  linarith only [h]

/-- All visits of a center-to-seed path remain in the narrow band.
Their speed bound uses the ambient broad metric. -/
theorem witness (sub : J ⊆ I) (w : W) :
    ∃ (path : S.Point → Prop) (time : S.Point → ℝ), Word step path z (L.x w) ∧
      (∀ u, path u → u.ht ∈ J ∧ 0 ≤ time u ∧ time u ≤ 4*r/10^8) ∧
      (∀ u v, path u → path v → dist u v ≤ |time u - time v|) := by
  obtain ⟨a,ha,p⟩ := L.nearby w
  obtain ⟨t⟩ := timed (x := z) (y := L.x w) sub p
  obtain ⟨path,time,word,range,speed⟩ := t.forget
  exact ⟨path,time,word,fun u hu => ⟨(range u hu).1,(range u hu).2.1,
    (range u hu).2.2.trans ha⟩,speed⟩

variable [Fintype V]

/-- A skipped column creates a non-neighbor switch with the two
actual vertex representatives on opposite sides. The premise here
is exactly the surviving *vertex* barrier test. -/
lemma no_drop (room : r < S.B) (w : W) (u v : S.Point) (hu : u.ht ∈ J)
    (e : step u v)
    (left : D.code P.a u.col < D.code P.a (L.x w).col)
    (right : D.code P.a (L.x w).col < D.code P.a v.col)
    (out : D.code P.a (L.y w).col < D.code P.a u.col ∨
      D.code P.a v.col < D.code P.a (L.y w).col)
    (near : dist (L.x w) u ≤ r) :
    P.field (L.x w) - r/10^20 ≤ P.field u := by
  obtain ⟨_,sw⟩ := e.resolve_left (fun h => (left.trans right).ne (congrArg _ h))
  obtain ⟨a,b,hx,hy,ok⟩ := (L.test w).survives
  rw [hx] at left right
  rw [hy] at out
  exact ok u hu (D.skipped_barrier P.a sw left right out)
    (skipped_reverse sw left right out) (metric_of_short room near)

include L in
/-- Build the packing data from the actual broad-band metric, paths
and old distance field. The range and speed tests refer to the same
choice of paths, even when a vertical step is retraced. -/
theorem model (hr : 0 < r) (thin : S.a ≤ r/10^20) (room : r < S.B)
    (sub : J ⊆ I) : Nonempty (Separation.Packing.Ball (UnitBand S hr) W) := by
  choose path time word range speed using L.witness sub
  refine ⟨{
    col := fun x => D.code P.a x.val.col
    link := D.coded P.a Set.univ
    order := D.coded_order P.a Set.univ
    step := fun x y => step x.val y.val
    symm := fun _ _ e => step.reverse e
    links := fun _ _ e => D.coded_step P.a e
    switch := ?_
    vertical := ?_
    s := fun x => P.field x.val / r
    q := fun n => P.level n / r
    lip := ?_
    transfer := ?_
    sublevel := ?_
    x := fun w => ⟨L.x w⟩
    y := fun w => ⟨L.y w⟩
    far := ?_
    cutoff := ?_
    ray := fun w => UnitBand.descent hr (L.test w).descending
    otherRay := fun w => UnitBand.descent hr (L.test w).partner
    padded := ?_
    z := ⟨z⟩
    path := fun w u => path w u.val
    travel := ?_
    time := fun w u => time w u.val / r
    range := ?_
    speed := ?_
    noDrop := ?_ }⟩
  · intro u v e ne
    rw [UnitBand.scaled,step.zero e (fun h => ne (congrArg _ h)),zero_div]
  · intro u v h
    rw [UnitBand.scaled,div_le_iff₀ hr]
    have col := D.code_inj P.a h
    have l := S.vertical u.val
    rw [col] at l
    linarith only [l,S.vertical v.val,thin,dist_triangle_left u.val v.val (S.mid v.val.col)]
  · intro u v
    rw [← sub_div,UnitBand.scaled]
    exact div_le_div_of_nonneg_right (P.lip _ _) hr.le
  · intro u
    rw [← sub_div,abs_div,abs_of_pos hr,div_le_iff₀ hr]
    linarith only [P.transfer u.val,thin]
  · intro u
    exact (P.sublevel u.val).weaken (fun _ h => div_le_div_of_nonneg_right h hr.le)
  · intro w
    rw [UnitBand.scaled,le_div_iff₀ hr,one_mul]
    exact metric_le room.le (L.test w).far
  · intro w
    rw [← sub_le_iff_le_add',← sub_div,div_le_iff₀ hr]
    dsimp only
    linarith only [(L.test w).cutoff]
  · intro w t ne
    rw [UnitBand.scaled,le_div_iff₀ hr]
    dsimp only
    linarith only [L.spaced hr thin room w t ne]
  · intro w
    exact (word w).map (fun u => (⟨u⟩ : UnitBand S hr)) (fun _ _ e => e) (fun _ h => h)
  · intro w u hu
    obtain ⟨_,lo,hi⟩ := range w u.val hu
    exact ⟨div_nonneg lo hr.le,(div_le_iff₀ hr).mpr (by linarith only [hi])⟩
  · intro w u v hu hv
    rw [← sub_div,abs_div,abs_of_pos hr,UnitBand.scaled]
    exact div_le_div_of_nonneg_right (speed w u.val v.val hu hv) hr.le
  · intro w t u v hu _ e _ left right out near
    rw [UnitBand.scaled,div_le_iff₀ hr,one_mul] at near
    have safe := L.no_drop room w u.val v.val (range t u.val hu).1 e left right out near
    rw [sub_le_comm,← sub_div,div_le_iff₀ hr]
    dsimp only
    linarith only [safe]

include L in
/-- Any finite choice of surviving groups with a seed in the same
narrow ball satisfies the universal packing estimate. -/
theorem bound [Fintype W] (hr : 0 < r) (thin : S.a ≤ r/10^20) (room : r < S.B)
    (sub : J ⊆ I) : Fintype.card W ≤ 1600000002 := by
  obtain ⟨B⟩ := L.model hr thin room sub
  exact B.bound

#print axioms skipped_reverse
#print axioms UnitBand.scaled
#print axioms UnitBand.descent
#print axioms spaced
#print axioms witness
#print axioms no_drop
#print axioms model
#print axioms bound

end Selection
end GNRS.Column.Root.Contour.Region
