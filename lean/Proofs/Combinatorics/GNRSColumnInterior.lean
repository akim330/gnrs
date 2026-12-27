import Proofs.Combinatorics.GNRSColumnStage
import Proofs.Combinatorics.GNRSColumnSeparationOffers
import Proofs.Combinatorics.GNRSColumnSeparationSurvives

/-!
# Interior height offsets for a pair

A single bad event at the first endpoint accounts for both heights.
Passing both tests puts the vertices on the two plateaus. Moreover
the whole closed narrow band lies inside the same broad band, so
its canonical outer index agrees with the broad index of the pair.
-/

noncomputable section
open scoped Classical
set_option maxRecDepth 4000
namespace GNRS.Column.Root.Contour.Stage
open SimpleGraph Problem Separation Links.Schedule

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {l : V → V → ℝ} {o : V}
  {R : Root G l o} {D : R.Contour} {F : R.Duo} {r s M : ℝ} {x y : V}
  {n : ℕ} (Z : D.Stage F r s M n)

/-- The height window includes every possible partner after the
height cutoff, even for the narrow tiling. -/
def threatened (i : Bool) (w u : ℝ) (h : Noises Bool n) :=
  Near i (Tiling.step w n) u (w/10000) (w/10) h

lemma threat_bound (i : Bool) {w : ℝ} (hw : 0 < w) (u : ℝ) (hn : 10000 ≤ n) :
    (Draw.noise Bool n).prob (threatened i w u) ≤ 21/100 := by
  rw [Draw.noise_prob]
  unfold threatened
  simpa only [Tiling.period] using height_bad i u (Tiling.positive hw n) hn

/-- No adverse boundary in either height tiling. -/
def Clear (r u : ℝ) (h : Noises Bool n) :=
  ¬ (threatened false (r/10^64) u h ∨ threatened true (r/10^100) u h)

lemma clear_chance (hr : 0 < r) (u : ℝ) (hn : 10000 ≤ n) :
    1/2 ≤ (Draw.noise Bool n).prob (Clear r u) := by
  unfold Clear
  rw [Draw.prob_not]
  have left := threat_bound false (show 0 < r/10^64 by positivity) u hn
  have right := threat_bound true (show 0 < r/10^100 by positivity) u hn
  have both := ((Draw.noise Bool n).prob_union _ _).trans (add_le_add left right)
  linarith only [both]

/-- Keep the index selected at u. A vertex at v has margin one tenth
of the width in that very band. -/
lemma flat_of_clear {w κ u v : ℝ} {i : Bool} {h : Noises Bool n}
    (hw : 0 < w) (width : κ*10^6*r = w)
    (clear : ¬ threatened i w u h) (close : |u-v| ≤ w/10000) :
    v ∈ Tiling.band w (h i) u ∧ Region.Plateau r κ (Tiling.low w (h i) u) v := by
  have a : ¬ Boundary (Tiling.step w n) u (w/10) (h i) :=
    fun b => clear ⟨u,by rw [sub_self,abs_zero]; positivity,b⟩
  have b : ¬ Boundary (Tiling.step w n) v (w/10) (h i) := fun d => clear ⟨v,close,d⟩
  obtain ⟨lo,hi,eq⟩ := Tiling.inside hw a
    (show |v-u| ≤ w/10 by rw [abs_sub_comm]; linarith only [close,hw])
  refine ⟨⟨lo.le,hi.le⟩,?_⟩
  have left := (Tiling.inside hw b (t := v-w/10)
    (by rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_pos (by positivity)])).1
  have right := (Tiling.inside hw b (t := v+w/10)
    (by rw [add_sub_cancel_left,abs_of_pos (by positivity)])).2.1
  have same : Tiling.low w (h i) v = Tiling.low w (h i) u := by unfold Tiling.low; rw [eq]
  rw [same] at left right
  unfold Region.Plateau
  rw [width]
  constructor <;> linarith only [left,right]

/-- The narrow band extends by at most one narrow width on either
side of the first vertex, well within the broad margin. -/
lemma nested (h : Noises Bool n) (k : (Z.broad h).Levels) (e : (Z.narrow h).Levels)
    (hx : (point R x).2 ∈ (Z.narrow h).band e)
    (bx : Region.Plateau r (1/10^70) ((Z.broad h).low k) (point R x).2) :
    (Z.broad h).idx ((Z.narrow h).low e) = k.val ∧
      (Z.narrow h).band e ⊆ (Z.broad h).band k := by
  let P := Z.broad h
  let T := Z.narrow h
  change T.low e ≤ (point R x).2 ∧ (point R x).2 ≤ T.low e + r/10^100 at hx
  have left : P.low k ≤ T.low e := by linarith only [Z.pos,bx.1,hx.2]
  have right : T.low e + r/10^100 ≤ P.low k + r/10^64 := by
    linarith only [Z.pos,bx.2,hx.1]
  refine ⟨(Tiling.index_iff P.width P.shift _ k).mpr ⟨left,?_⟩, Set.Icc_subset_Icc left right⟩
  exact lt_of_lt_of_le (lt_add_of_pos_right _ T.width) right

/-- The particular levels are chosen before the radial shifts. -/
theorem interior (h : Noises Bool n) (E : D.Eligible F r x y)
    (clear : Clear r (point R x).2 h) :
    ∃ (k : (Z.broad h).Levels) (e : (Z.narrow h).Levels),
      (Z.broad h).idx ((Z.narrow h).low e) = k.val ∧
      (Z.narrow h).band e ⊆ (Z.broad h).band k ∧
      (point R x).2 ∈ (Z.narrow h).band e ∧ (point R y).2 ∈ (Z.narrow h).band e ∧
      Region.Plateau r (1/10^70) ((Z.broad h).low k) (point R x).2 ∧
      Region.Plateau r (1/10^70) ((Z.broad h).low k) (point R y).2 ∧
      Region.Plateau r (1/10^106) ((Z.narrow h).low e) (point R x).2 ∧
      Region.Plateau r (1/10^106) ((Z.narrow h).low e) (point R y).2 := by
  let P := Z.broad h
  let T := Z.narrow h
  obtain ⟨c,d⟩ := not_or.mp clear
  have w : 1/10^70*10^6*r = r/10^64 := by ring
  have g : 1/10^106*10^6*r = r/10^100 := by ring
  have bx := (flat_of_clear P.width w c (v := (point R x).2)
    (by rw [sub_self,abs_zero]; exact div_nonneg P.width.le (by norm_num))).2
  have by' := (flat_of_clear P.width w c (v := (point R y).2)
    (by linarith only [E.height,E.pos])).2
  obtain ⟨hx,nx⟩ := flat_of_clear T.width g d (v := (point R x).2)
    (by rw [sub_self,abs_zero]; exact div_nonneg T.width.le (by norm_num))
  obtain ⟨hy,ny⟩ := flat_of_clear T.width g d (v := (point R y).2)
    (by linarith only [E.height])
  obtain ⟨outer,sub⟩ := Z.nested h (P.level x) (T.level x) (x := x) hx bx
  exact ⟨P.level x,T.level x,outer,sub,hx,hy,bx,by',nx,ny⟩

#print axioms threat_bound
#print axioms clear_chance
#print axioms flat_of_clear
#print axioms nested
#print axioms interior

end GNRS.Column.Root.Contour.Stage
