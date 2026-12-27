import Proofs.Combinatorics.GNRSColumnCommon
import Proofs.Combinatorics.GNRSColumnSeparationGrid

/-!
# Finite interpolation on a band with a given noncrossing contour

This connects the portal geometry and actual shared table to the
probability estimate in the pinned `interpolation.tex`. The ball
includes every representative reachable by a path of cost at most ρ.
The path estimate holds even when the path exceeds the cap used for
the auxiliary pseudometric.
-/

noncomputable section
open scoped Classical
namespace GNRS.Column.Root.Contour.Region
open SimpleGraph Links Interpolation

variable {V : Type*} {G : SimpleGraph V} {l : V → V → ℝ} {o : V}
  {R : Root G l o} {D : R.Contour} {I : Set ℝ}
  {S : Region D I} {i j : R.Index} {s t r : ℝ}

variable (A : Data S.Point) {n m : ℕ}

variable {A} {x y : S.Point} {ρ : ℝ}

/-- Along a column we use a single global 1-Lipschitz formula. -/
theorem line (hm : 0 < m) (a : Table A m) (i : R.Index) (hs : s ∈ I) (ht : t ∈ I) :
    |Q A hm a ⟨i,s,hs⟩ - Q A hm a ⟨i,t,ht⟩| ≤ |t-s| := by
  apply (short (chain A hm a i) (depth A i) ⟨i,s,hs⟩ ⟨i,t,ht⟩).trans
  have p := Travel.vertical (D := D.links) (a := i) (.start hs) ht
  exact (p.bounds S.B).trans_eq (zero_add _)

/-- The shared names give agreement across every horizontal switch.
Sum the vertical estimates over an actual path. -/
theorem travel (thin : Thin A) (hm : 0 < m) (a : Table A m)
    (here : S.Here i) (hs : s ∈ I) (p : D.links.Travel I i s j t r) :
    |Q A hm a ⟨i,s,hs⟩ - Q A hm a ⟨j,t,p.finish⟩| ≤ r := by
  induction p with
  | start => simp
  | @vertical j u t r p ht ih =>
    exact (abs_sub_le _ (Q A hm a ⟨j,u,p.finish⟩) _).trans
      (add_le_add ih (line hm a j p.finish ht))
  | @cross v w t r p sw ih =>
    have hy : (⟨w,t,p.finish⟩ : S.Point) ∈ ball ⟨v,t,p.finish⟩ 0 :=
      ⟨0,le_rfl,(Travel.start p.finish).cross sw⟩
    have hv := reachable (x := ⟨i,s,hs⟩) (y := ⟨v,t,p.finish⟩) (ρ := r) here ⟨r,le_rfl,p⟩
    rw [← (switch thin hv hy hm a).1]
    exact ih

/-- The intrinsic distance is the infimum over routes in this
component, with no cap. Reachability supplies a competitor. -/
theorem intrinsic (thin : Thin A) (hm : 0 < m) (a : Table A m)
    (hx : S.Here x.col) (hy : S.Here y.col) :
    |Q A hm a x - Q A hm a y| ≤
      sInf {r | D.links.Travel I x.col x.ht y.col y.ht r} := by
  obtain ⟨r,p⟩ := hx
  obtain ⟨s,q⟩ := hy
  exact le_csInf ⟨_,(p.vertical x.mem).back.join (q.vertical y.mem)⟩
    (fun _ path => travel thin hm a ⟨r,p⟩ x.mem path)

open Separation

variable [Fintype V]
/-- Only the indexing set is given a finite enumeration. The event
can still quantify over all real heights in the band. -/
scoped instance keyFinite (A : Data S.Point) : Fintype (Key A) := Fintype.ofFinite _

/-- A split is a change of the global name anywhere on the ball. -/
def splitEvent (A : Data S.Point) (hm : 0 < m) (x : S.Point) (ρ : ℝ) (a : Table A m) :=
  ∃ y ∈ ball x ρ, label A hm a x ≠ label A hm a y

/-- Whole-ball stability for the actual pasted interpolation. The
integer M is chosen from the contraction slack alone. -/
theorem stability (thin : Thin A) (hm : 0 < m) (here : S.Here x.col)
    (hr : 0 ≤ ρ) (small : 500*ρ ≤ A.ζ*A.δ) {M : ℕ}
    (budget : 13 ≤ A.ζ*((M : ℝ)-1)) :
    mass uniform (splitEvent A hm x ρ) ≤
      (6*((M : ℝ)+1))^2 * (4*ρ + A.q / m) / A.q := by
  obtain ⟨z,hz,all⟩ := common thin here hr small
  let n := depth A z.col
  let J := grid A hm z.col n (bound A z.col)
  have hz' := reachable here hz
  have test (a : Table A m) (bad : splitEvent A hm x ρ a) :
      ∃ y ∈ ball x ρ, pick (J.nodes a) n x ≠ pick (J.nodes a) n y := by
    obtain ⟨y,hy,ne⟩ := bad
    refine ⟨y,hy,fun eq => ne ?_⟩
    change pick (chain A hm a z.col) (depth A z.col) x =
      pick (chain A hm a z.col) (depth A z.col) y at eq
    rw [((all x (center x hr)).2 hm a).2, ((all y hy).2 hm a).2]
    dsimp only
    rw [eq]
  refine (mass_mono (fun a => by unfold uniform; positivity) test).trans ?_
  apply J.stable (ball x ρ) x (center x hr) (M := M) (ρ := ρ)
  · rintro y ⟨r,hr,p⟩
    exact (p.back.bounds S.B).trans hr
  · exact fun a => spaced hm a thin hz' (below A z.col)
  · intro a y hy
    have h := accurate hm a thin y (reachable here hy)
    rw [((all y hy).2 hm a).1] at h
    exact h
  · intro lt y hy k
    have level := S.level hz' ((increasing A (Nat.sub_le n M)).trans (below A z.col))
      (thin.dichotomy _) k
    refine far_of_radial (o := S.mid S.u) (a := S.a) (by linarith [thin.width,S.band.pos])
      budget lt ?_ ?_
    · change threshold A (depth A z.col) - S.a ≤ _
      linarith only [(all y hy).1, S.radial_lower y, S.band.pos]
    · change S.b (S.port (threshold A (n-M)) z.col k) ≤ threshold A (n-M) + 2*S.a
      linarith only [level.2,S.band.pos]

#print axioms line
#print axioms travel
#print axioms intrinsic
#print axioms stability
end GNRS.Column.Root.Contour.Region
