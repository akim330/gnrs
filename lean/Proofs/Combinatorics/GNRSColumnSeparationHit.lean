import Proofs.Combinatorics.GNRSColumnSchedule
import Proofs.Combinatorics.GNRSColumnChartLocal

/-!
# Separation witnesses in the actual recorded frame

In one step of the pinned planar construction the field changes in the
old variables, then chart coordinates may be replaced. Here the ordinary
cutoff, low-tip, main clipping, secondary clipping and ordered increment
tests produce `Schedule.Hit` for the *new* frame. The compared points only
need to share the old chart. `GNRSColumnGeometryMode` supplies the
choice of a successful test at suitable offsets, and `GNRSColumnStep`
proves the probability bound after averaging over all the offsets.
-/

noncomputable section
namespace GNRS.Column
open SimpleGraph Problem Separation

/-- On the plateau the displacement is the signed, scaled transverse
coordinate. We keep the transverse value in original units as in the
definition of `orderedMove`. -/
lemma ordered_plateau {κ s t : ℝ} (σ : Bool) (hs : 0 < s)
    (low : s / 10^10 ≤ |t|) (high : |t| ≤ 8 * s) :
    orderedMove κ s t 1 σ = withSign σ (κ / 10^22 * t) := by
  have lo : 1 / 10^10 ≤ |t| / s := (le_div_iff₀ hs).mpr (by linarith)
  have hi : |t| / s ≤ 8 := (div_le_iff₀ hs).mpr high
  have flat : trapezoid (|t| / s) = 1 := by
    have h : 1 ≤ min (20000000000 * (|t| / s) - 1) ((10 - |t| / s) / 2) :=
      le_min (by linarith only [lo]) (by linarith only [hi])
    rw [trapezoid, min_eq_left h, max_eq_right zero_le_one]
  rw [orderedMove, flat, mul_one, mul_one]

/-- With a shared fair sign, at least one choice gives a gain on two
opposite arcs, regardless of the difference before the increment. -/
lemma ordered_choice (a b : ℝ) {κ s t u : ℝ} (hs : 0 < s) (hk : 0 ≤ κ)
    (tl : s / 10^10 ≤ |t|) (th : |t| ≤ 8 * s)
    (ul : s / 10^10 ≤ |u|) (uh : |u| ≤ 8 * s)
    (opposite : |t - u| = |t| + |u|) :
    ∃ σ : Bool, (2 * κ / 10^32) * s ≤
      |(a + orderedMove κ s t 1 σ) - (b + orderedMove κ s u 1 σ)| := by
  let c := κ / 10^22 * (t - u)
  have large : (2 * κ / 10^32) * s ≤ |c| := by
    rw [show c = κ / 10^22 * (t - u) by rfl, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ κ / 10^22), opposite]
    linarith only [mul_le_mul_of_nonneg_left tl hk,mul_le_mul_of_nonneg_left ul hk]
  have signs : |c| ≤ |a - b + c| ∨ |c| ≤ |a - b - c| := by
    have bound := abs_sub (a - b + c) (a - b - c)
    rw [show a - b + c - (a - b - c) = 2 * c by ring, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)] at bound
    by_contra! h
    linarith
  rcases signs with h | h
  · refine ⟨true,large.trans (h.trans_eq ?_)⟩
    rw [ordered_plateau _ hs tl th,ordered_plateau _ hs ul uh]
    simp only [withSign, ↓reduceIte]
    unfold c
    congr 1
    ring
  · refine ⟨false,large.trans (h.trans_eq ?_)⟩
    rw [ordered_plateau _ hs tl th,ordered_plateau _ hs ul uh]
    simp only [withSign, Bool.false_eq_true, ↓reduceIte]
    unfold c
    congr 1
    ring

namespace Root.Links.Schedule

variable {V : Type*} {G : SimpleGraph V} {l : V → V → ℝ} {o : V}
  {R : Root G l o} {D : R.Links} {m N j : ℕ} {base : ℤ} {i : Fin m}
  {T : Schedule D base i N} {P : R.Index × ℝ → ℝ} {b : ℝ} {x y : V}

/-- Evaluate the recorded event using its old variables, even if the
winning atom was recorded in a different coordinate system. -/
lemma old_event (u : Update D.metric Prod.snd (radius base i j)
    (T.state (j+1)) (T.state j) P) (p : R.Index × ℝ) :
    T.event j p 0 = ((T.state (j+1)).chart p).region p.2 (P p) := by
  ext ω
  exact u.test_old ω p

/-- A height difference or a transient field difference suffices in
either system, even when the points have different new identifiers. -/
theorem gap_hit (split : Bool) (u : Update D.metric Prod.snd (radius base i j)
    (T.state (j+1)) (T.state j) P)
    (same : (T.state (j+1)).name (point R y) = (T.state (j+1)).name (point R x))
    (gap : b * radius base i j ≤ |(point R x).2 - (point R y).2| ∨
      b * radius base i j ≤ |P (point R x) - P (point R y)|) :
    T.Hit split b x y j := by
  obtain ⟨hf,gain⟩ := field_mass ((T.state (j+1)).chart (point R x)) _ _ _ _ gap
  refine ⟨false,point R x,_,by simp,hf,?_,gain⟩
  simp only [old_event u, Frame.chart, same]
  exact Set.Subset.rfl

/-- A tip is tested at one sign only. Later updates are already
accounted for in `Schedule.survives` using its geometric barrier. -/
theorem barrier_hit (u : Update D.metric Prod.snd (radius base i j)
    (T.state (j+1)) (T.state j) P) (hb : 0 ≤ b) {q : R.Index × ℝ}
    (barrier : D.Barrier x y q)
    (same : (T.state (j+1)).name (point R y) = (T.state (j+1)).name (point R x))
    (tip : (T.state (j+1)).name q = (T.state (j+1)).name (point R x))
    (σ : Bool)
    (high : ∀ z ∈ ({point R x,point R y} : Set (R.Index × ℝ)),
      2 * b * radius base i j ≤ (z.2 + withSign σ (P z)) - (q.2 + withSign σ (P q))) :
    T.Hit true b x y j := by
  let A := (T.state (j+1)).chart (point R x)
  let f := fun z : R.Index × ℝ => fun s => z.2 + withSign s (P z)
  have sz (z) (hz : z ∈ ({point R x,point R y} : Set (R.Index × ℝ))) :
      4 * b * radius base i j / 2 ≤ f z σ - f q σ := by
    dsimp [f]
    linarith only [high z hz]
  obtain ⟨S,hf,gain,incl⟩ := tip_mass A _ _ _ σ
    (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hb) u.pos.le)
    (sz (point R x) (by simp)) (sz (point R y) (by simp))
  refine ⟨true,q,S,fun _ => ⟨rfl,barrier⟩,hf,?_,by linarith only [gain]⟩
  rw [old_event u, old_event u, old_event u]
  simp only [Frame.chart,same,tip]
  exact incl

/-- In the favorable orientation exactly one endpoint's field moves.
Its absolute movement minus the old gap is a lower bound on the new
gap, irrespective of the orientation used to record the branch. -/
lemma moved_hit (split : Bool) (u : Update D.metric Prod.snd (radius base i j)
    (T.state (j+1)) (T.state j) P)
    (same : (T.state (j+1)).name (point R y) = (T.state (j+1)).name (point R x))
    (stay : P (point R y) = (T.state (j+1)).field (point R y))
    (small : |(T.state (j+1)).field (point R x) - (T.state (j+1)).field (point R y)|
      ≤ b * radius base i j)
    (move : 2 * b * radius base i j ≤ |P (point R x) - (T.state (j+1)).field (point R x)|) :
    T.Hit split b x y j := by
  apply gap_hit split u same
  right
  rw [stay]
  have bound := abs_sub_le (P (point R x)) ((T.state (j+1)).field (point R y))
    ((T.state (j+1)).field (point R x))
  rw [abs_sub_comm ((T.state (j+1)).field (point R y))] at bound
  linarith only [bound,small,move]

/-- Main clipping either succeeds on the selected orientation or supplies
the geometric descending path needed by the packing estimate. -/
theorem main_hit_or_ray {X : Type*} [PseudoMetricSpace X]
    (E : X → X → Prop) (s : X → ℝ) (front : Set X) (w : X)
    {center f h κ : ℝ} (near : s w ≤ center + 1 / 100)
    (plateau : center + 2 ≤ h)
    (interp : extension s front center w - 1 / 10^27 ≤ f)
    (padded : ∀ z ∈ front, 1 / 100000 ≤ dist w z ∧ dist w z ≤ 1 / 100)
    (geodesic : ∀ z ∈ front, Packing.Word E (fun v => dist w v + dist v z ≤ dist w z) w z)
    (u : Update D.metric Prod.snd (radius base i j) (T.state (j+1)) (T.state j) P)
    (same : (T.state (j+1)).name (point R y) = (T.state (j+1)).name (point R x))
    (stay : P (point R y) = (T.state (j+1)).field (point R y))
    (cutoff : |(T.state (j+1)).field (point R x) - (T.state (j+1)).field (point R y)|
      ≤ κ / 10^27 * radius base i j)
    (σ : Bool) (hk : 0 ≤ κ)
    (move : P (point R x) - (T.state (j+1)).field (point R x) =
      withSign σ (radius base i j * κ * (mainClip (s w) f h - s w))) :
    T.Hit true (κ / 10^27) x y j ∨ Packing.Descent E s w := by
  rcases le_total (mainClip (s w) f h) (s w + 2 / 10^27) with small | large
  · exact .inr (main_descent E s front w near plateau interp padded geodesic small)
  left
  refine moved_hit true u same stay cutoff ?_
  rw [move,abs_withSign]
  refine le_trans ?_ (le_abs_self _)
  linarith only [mul_le_mul_of_nonneg_left large (mul_nonneg u.pos.le hk)]

/-- If the no-change mode did not already pay, isolating one admitted
group gives an immediate lower bound in system B. -/
theorem admitted_hit (u : Update D.metric Prod.snd (radius base i j)
    (T.state (j+1)) (T.state j) P)
    (same : (T.state (j+1)).name (point R y) = (T.state (j+1)).name (point R x))
    (stay : P (point R y) = (T.state (j+1)).field (point R y))
    {κ : ℝ} (hk : 0 ≤ κ)
    (small : |(T.state (j+1)).field (point R x) - (T.state (j+1)).field (point R y)|
      ≤ κ / 10^10 * radius base i j)
    (σ ordinary : Bool) {c q h L α a : ℝ}
    (interp : q ≤ 1 / 10^11) (noise : 0 ≤ α) (plateau : c + 2 ≤ h)
    (supported : ordinary = true → c - 10 / 10^14 ≤ L)
    (variation : a ≤ c + 60 / 10^14)
    (move : P (point R x) - (T.state (j+1)).field (point R x) =
      withSign σ (radius base i j * κ * (max a (proposal ordinary c q h L α) - a))) :
    T.Hit false (κ / 10^10) x y j := by
  have large := (secondary_raise ordinary interp noise plateau supported variation).trans
    (le_max_right a _)
  refine moved_hit false u same stay small ?_
  rw [move,abs_withSign]
  refine le_trans ?_ (le_abs_self _)
  have nn := mul_nonneg u.pos.le hk
  linarith only [mul_le_mul_of_nonneg_left large nn,nn]

/-- A sign from `ordered_choice` succeeds in the recorded frame. -/
theorem ordered_hit (u : Update D.metric Prod.snd (radius base i j)
    (T.state (j+1)) (T.state j) P)
    (same : (T.state (j+1)).name (point R y) = (T.state (j+1)).name (point R x))
    {κ t v : ℝ} {σ : Bool}
    (moveX : P (point R x) - (T.state (j+1)).field (point R x) =
      orderedMove κ (radius base i j) t 1 σ)
    (moveY : P (point R y) - (T.state (j+1)).field (point R y) =
      orderedMove κ (radius base i j) v 1 σ)
    (choice : 2 * κ / 10^32 * radius base i j ≤
      |((T.state (j+1)).field (point R x) + orderedMove κ (radius base i j) t 1 σ) -
       ((T.state (j+1)).field (point R y) + orderedMove κ (radius base i j) v 1 σ)|) :
    T.Hit false (2 * κ / 10^32) x y j := by
  apply gap_hit false u same
  right
  rwa [← moveX, ← moveY, add_sub_cancel, add_sub_cancel] at choice

#print axioms ordered_plateau
#print axioms ordered_choice
#print axioms old_event
#print axioms gap_hit
#print axioms barrier_hit
#print axioms moved_hit
#print axioms main_hit_or_ray
#print axioms admitted_hit
#print axioms ordered_hit

end Root.Links.Schedule
end GNRS.Column
