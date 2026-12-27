import Proofs.Combinatorics.GNRSColumnChartRound

/-!
# Deterministic gluing of component maxima

Start at a winning point and follow one vertical segment. Either that
proposal is available at the other endpoint or one meets a point where
the same proposal is below the old comparison. In the latter case the
two variations are charged to the two disjoint pieces of the segment.
At switches either the proposal is available on both sides or a frontier
margin rules out a win. These one-sided arguments apply separately to
the two endpoint winners, irrespective of the number of proposals.
-/

noncomputable section
open scoped Classical
namespace GNRS.Column.Root.Contour.Region
open SimpleGraph Set Links

variable {V B : Type*} [Fintype V] {G : SimpleGraph V} {l : V → V → ℝ} {o : V}
  {R : Root G l o} {D : R.Contour} {J : Set ℝ} {S : Region D J}
  {r κ s : ℝ} {can : Bool} {F : Plane (R.Index × ℝ)}
  {A : Valid D κ r can F}

/-- The length identity for the two parts of a stopped vertical leg. -/
lemma split_length {x y z : ℝ} (hz : z ∈ uIcc x y) : |x-z| + |z-y| = |x-y| := by
  rcases mem_uIcc.mp hz with ⟨h,k⟩ | ⟨h,k⟩
  · rw [abs_of_nonpos (sub_nonpos.mpr h), abs_of_nonpos (sub_nonpos.mpr k),
      abs_of_nonpos (sub_nonpos.mpr (h.trans k))]
    ring
  · rw [abs_of_nonneg (sub_nonneg.mpr k), abs_of_nonneg (sub_nonneg.mpr h),
      abs_of_nonneg (sub_nonneg.mpr (h.trans k))]
    ring

omit [Fintype V] in
lemma line_travel {i : R.Index} {x y : ℝ} (hx : x ∈ J) (hy : y ∈ J) :
    D.links.Travel J i x i y |x-y| := by
  simpa only [zero_add,abs_sub_comm y x] using
    (Travel.start (D := D.links) (a := i) hx).vertical hy

namespace Round

/-- The tests involve only an individual proposal at a time. -/
structure Tests (C : Round A S B) : Prop where
  gain : ∀ b (x : S.Point), S.Here x.col → C.domain b x →
    (C.input b x).1 - A.old C.σ (point x) ≤ 4*r
  slope : ∀ b (x y : S.Point), S.Here x.col → S.Here y.col → C.domain b x → C.domain b y →
    ∀ t, D.links.Travel J x.col x.ht y.col y.ht t →
      D.links.Travel (A.model (F.name (point x))).band x.col x.ht y.col y.ht t →
      κ * ((C.input b x).1 - (C.input b y).1) ≤ t/10000
  stop : ∀ b (x : S.Point), S.Here x.col → C.domain b x → ∀ t,
    ∃ (z : ℝ) (hz : z ∈ J), z ∈ uIcc x.ht t ∧ C.domain b ⟨x.col,z,hz⟩ ∧
      (z = t ∨ (C.input b ⟨x.col,z,hz⟩).1 ≤ A.old C.σ (x.col,z))
  cross : ∀ b (x : S.Point), S.Here x.col → C.domain b x → ∀ j, D.links.Switch x.col j x.ht →
    C.domain b ⟨j,x.ht,x.mem⟩ ∨ (C.input b x).1 ≤ A.old C.σ (point x)

namespace Tests
variable [Fintype B] {C : Round A S B} (T : Tests C)
    (hk : 0 < κ) (tiny : κ ≤ 1/10^6)

include hk tiny in
/-- An old endpoint can be compared with the result at the other
endpoint by monotonicity, with the same cost as on an unedited chart. -/
lemma old_to_result {x y : R.Index × ℝ} (eq : F.name x = F.name y)
    (p : D.links.Travel (A.model (F.name x)).band x.1 x.2 y.1 y.2 s) :
    κ * (A.old C.σ x - (C.result y).1) ≤ s/10000 := by
  refine (mul_le_mul_of_nonneg_left (sub_le_sub_left (C.base y) _) hk.le).trans ?_
  rw [Valid.old,Valid.old,← eq]
  have h := (A.model (F.name x)).comparison_slope C.σ p
  rw [abs_sub_comm] at h
  exact (mul_le_mul_of_nonneg_left (le_abs_self _) hk.le).trans
    ((mul_le_mul tiny h (abs_nonneg _) (by norm_num)).trans
      (by linarith only [(abs_nonneg _).trans p.height]))

include T hk tiny in
/-- The endpoint comparison in whichever group wins on the left. -/
lemma line (i : R.Index) (x y : ℝ)
    (same : ∀ z ∈ uIcc x y, F.name (i,z) = F.name (i,x)) :
    κ * ((C.result (i,x)).1 - (C.result (i,y)).1) ≤ |x-y|/10000 := by
  have walk {a b : ℝ} (e : F.name (i,a) = F.name (i,b)) :
      D.links.Travel (A.model (F.name (i,a))).band i a i b |a-b| :=
    line_travel (A.mem (i,a)) (by rw [e]; exact A.mem (i,b))
  have eq := (same y right_mem_uIcc).symm
  rcases C.wins (i,x) with keep | ⟨b,mem,here,dom,_,win⟩
  · rw [keep]
    exact old_to_result hk tiny eq (walk eq)
  rw [win]
  obtain ⟨z,hz,bt,hdom,stop⟩ := T.stop b ⟨i,x,mem⟩ here dom y
  have inner := T.slope b ⟨i,x,mem⟩ ⟨i,z,hz⟩ here here dom hdom
    |x-z| (line_travel mem hz) (walk (same z bt).symm)
  rcases stop with rfl | off
  · have top := (C.maximum ⟨i,z,hz⟩ here).top b hdom
    exact (mul_le_mul_of_nonneg_left (sub_le_sub_left top _) hk.le).trans inner
  have other := (same z bt).trans eq
  have outer := old_to_result (C := C) hk tiny other (walk other)
  rw [← split_length bt]
  dsimp only at inner off ⊢
  linarith only [inner,outer,mul_le_mul_of_nonneg_left off hk.le]

include T hk tiny in
/-- A zero-cost switch cannot change the comparison value, even when
only one of the two representatives is in the proposal's domain. -/
lemma cross_le (i j : R.Index) (t : ℝ) (sw : D.links.Switch i j t)
    (eq : F.name (i,t) = F.name (j,t)) :
    κ * ((C.result (i,t)).1 - (C.result (j,t)).1) ≤ 0/10000 := by
  have old := (Travel.start (A.mem (i,t))).cross sw
  rcases C.wins (i,t) with keep | ⟨b,mem,here,dom,lt,win⟩
  · rw [keep]
    exact old_to_result hk tiny eq old
  rw [win]
  rcases T.cross b ⟨i,t,mem⟩ here dom j sw with there | off
  · have here' : S.Here j := by
      obtain ⟨_,p⟩ := here
      exact ⟨_,((p.vertical mem).cross sw).vertical S.band.mid⟩
    have top := (C.maximum ⟨j,t,mem⟩ here').top b there
    exact (mul_le_mul_of_nonneg_left (sub_le_sub_left top _) hk.le).trans
      (T.slope b ⟨i,t,mem⟩ ⟨j,t,mem⟩ here here' dom there 0 ((Travel.start mem).cross sw) old)
  exact (lt.not_ge off).elim

/-- Opposite one-sided comparison bounds in one old chart give a
two-sided bound in the physical threshold coordinates. -/
lemma signal_bound {x y : R.Index × ℝ} (eq : F.name x = F.name y)
    (left : κ * ((C.result x).1 - (C.result y).1) ≤ s/10000)
    (right : κ * ((C.result y).1 - (C.result x).1) ≤ s/10000) :
    |C.award.signal F κ x - C.award.signal F κ y| ≤ s/10000 := by
  rw [C.signal,C.signal,eq,physical,physical,withSign_sub,← mul_sub,abs_le]
  exact ⟨by linarith only [right],left⟩

include T hk tiny in
/-- These tests prove the required transient estimate along every
shortest path, including paths whose switches change membership. -/
theorem pieces : D.links.Pieces (F.frame 0) (C.award.signal F κ) where
  line i a b j same := by
    intro x hx y hy
    apply signal_bound ((same x hx).trans (same y hy).symm)
    · exact T.line hk tiny i x y (fun z hz =>
        (same z (uIcc_subset_uIcc hx hy hz)).trans (same x hx).symm)
    · rw [abs_sub_comm x y]
      exact T.line hk tiny i y x (fun z hz =>
        (same z (uIcc_subset_uIcc hy hx hz)).trans (same y hy).symm)
  switch i j t sw same := by
    have bound := signal_bound same (T.cross_le hk tiny i j t sw same)
      (T.cross_le hk tiny j i t (D.links.reverse_switch sw) same.symm)
    rw [zero_div] at bound
    exact sub_eq_zero.mp (abs_nonpos_iff.mp bound)

include T hk tiny in
theorem edit (hr : 0 < r) :
    Plane.Edit D.links.metric Prod.snd r F (C.award.new A) (C.award.signal F κ) :=
  C.award.edit A hr (fun _ _ h => (C.support (s := 0) h).2.2.1)
    (C.movement hr hk tiny T.gain) (T.pieces hk tiny)

#print axioms old_to_result
#print axioms line
#print axioms cross_le
#print axioms signal_bound
#print axioms pieces
#print axioms edit
end Tests
end Round
#print axioms split_length
#print axioms line_travel
end GNRS.Column.Root.Contour.Region
