import Proofs.Combinatorics.GNRSColumnChartTable
import Proofs.Combinatorics.GNRSColumnChartPaths

/-!
# Height tilings and the closed ball of all column representatives

Use one grid offset in each tiling, with an integer index for each
band. If no endpoint is within the test radius of the center height,
all representatives in the metric ball are strictly inside the same
band. Their shortest routes from the center stay in that band.
-/

noncomputable section
open scoped Classical
namespace GNRS.Column
open Separation

namespace Tiling
variable {m : ℕ} {w h ρ : ℝ} {j : Fin (m+1)}

/-- One of m+1 equally spaced offsets in one period of width w. -/
def step (w : ℝ) (m : ℕ) := w / (m + 1 : ℝ)

lemma positive (hw : 0 < w) (m : ℕ) : 0 < step w m := by unfold step; positivity

lemma period (w : ℝ) (m : ℕ) : step w m * (m + 1 : ℝ) = w :=
  div_mul_cancel₀ _ (by positivity)

/-- Lower endpoint of band k. -/
def edge (w : ℝ) (j : Fin (m+1)) (k : ℤ) :=
  step w m * ((j.val : ℤ) + (m+1 : ℤ) * k : ℤ)

lemma edge_eq (w : ℝ) (j : Fin (m+1)) (k : ℤ) :
    edge w j k = step w m * j.val + w * k := by
  unfold edge
  push_cast
  rw [mul_add,← mul_assoc,period]

lemma next (w : ℝ) (j : Fin (m+1)) (k : ℤ) : edge w j (k+1) = edge w j k + w := by
  rw [edge_eq,edge_eq,Int.cast_add,Int.cast_one]
  ring

/-- A boundary point is assigned to the band on its right. The
formulas themselves can be evaluated on both closed bands. -/
def index (w : ℝ) (j : Fin (m+1)) (h : ℝ) := ⌊(h - step w m * j.val) / w⌋

lemma index_iff (hw : 0 < w) (j : Fin (m+1)) (h : ℝ) (k : ℤ) :
    index w j h = k ↔ h ∈ Set.Ico (edge w j k) (edge w j k + w) := by
  rw [index, Int.floor_eq_iff, Set.mem_Ico, edge_eq, le_div_iff₀ hw, div_lt_iff₀ hw]
  constructor <;> rintro ⟨l,u⟩ <;> constructor <;> linarith

def low (w : ℝ) (j : Fin (m+1)) (h : ℝ) := edge w j (index w j h)
def band (w : ℝ) (j : Fin (m+1)) (h : ℝ) := Set.Icc (low w j h) (low w j h + w)

/-- A single center test handles all heights in the closed ball,
including when a switch has several representatives. -/
theorem inside (hw : 0 < w) (avoid : ¬ Boundary (step w m) h ρ j)
    {t : ℝ} (near : |t-h| ≤ ρ) :
    low w j h < t ∧ t < low w j h + w ∧ index w j t = index w j h := by
  have mem := (index_iff hw j h _).mp rfl
  have far (k : ℤ) : ρ < |h - edge w j k| := lt_of_not_ge (fun h => avoid ⟨k,h⟩)
  have lo := far (index w j h)
  have hi := far (index w j h + 1)
  rw [abs_of_nonneg (sub_nonneg.mpr mem.1)] at lo
  rw [next,abs_of_nonpos (sub_nonpos.mpr mem.2.le)] at hi
  obtain ⟨a,b⟩ := abs_le.mp near
  have left : low w j h < t := by unfold low; linarith only [a,lo]
  have right : t < low w j h + w := by unfold low; linarith only [b,hi]
  exact ⟨left,right,(index_iff hw j t _).mpr ⟨left.le,right⟩⟩

theorem covers (hw : 0 < w) (avoid : ¬ Boundary (step w m) h ρ j)
    (t : ℝ) (near : |t-h| ≤ ρ) : t ∈ band w j h := by
  obtain ⟨a,b,_⟩ := inside hw avoid near
  exact ⟨a.le,b.le⟩

/-- One height tiling costs at most twice the relative radius plus
one grid unit. Its offset may belong to a larger product table. -/
theorem estimate {I : Type*} [Fintype I] [DecidableEq I] (i : I) (m : ℕ)
    (hw : 0 < w) (h : ℝ) (hr : 0 ≤ ρ) :
    mass Separation.uniform (fun a : Noises I m => Boundary (step w m) h ρ (a i)) ≤
      (2*ρ + step w m) / w := by
  rw [marginal]
  simpa only [period] using boundary_mass m h (positive hw m) hr

#print axioms positive
#print axioms period
#print axioms edge_eq
#print axioms next
#print axioms index_iff
#print axioms inside
#print axioms covers
#print axioms estimate
end Tiling

namespace Root
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V} {l : V → V → ℝ} {o : V}
  {R : Root G l o} {D : R.Contour} {J : Set ℝ} {S : Contour.Region D J}
  {L : R.Links} {x : R.Index × ℝ} {ρ : ℝ}

namespace Links

/-- All closed-ball representatives, with no quotient or chosen copy
of a switching point. -/
abbrev Disk (L : R.Links) (x : R.Index × ℝ) (ρ : ℝ) :=
  {y : R.Index × ℝ // L.metric x y ≤ ρ}

def origin [Fintype V] (L : R.Links) (x : R.Index × ℝ) (hr : 0 ≤ ρ) : L.Disk x ρ :=
  ⟨x,(L.metric_self _).le.trans hr⟩

/-- A route starting at height h lies in any band containing the full
height window of its cost. The second subroute has the first cost
already spent, so its required height window is smaller. -/
lemma Route.in_band {i j : R.Index} {h k u : ℝ} (path : L.Route i h j k u)
    (window : ∀ t, |t-h| ≤ u → t ∈ J) : L.Travel J i h j k u := by
  induction path with
  | line i h k =>
    have start := window h (by simp)
    simpa using (Travel.start (D := L) (a := i) start).vertical (window k le_rfl)
  | switch sw => exact (Travel.start (window _ (by simp))).cross sw
  | @chain i h j k n s u v p q ih ih' =>
    refine (ih (fun t ht => window _ (ht.trans (le_add_of_nonneg_right
      ((abs_nonneg _).trans (L.height_bound q)))))).join (ih' ?_)
    exact fun t ht => window t ((abs_sub_le t k h).trans
      (by linarith only [ht,L.height_bound p]))

end Links

namespace Contour.Region
variable (S : Region D J)

/-- Convert a physical point to the chosen representative in the band. -/
def view [Fintype V] (window : ∀ t, |t-x.2| ≤ ρ → t ∈ J) (u : D.links.Disk x ρ) : S.Point :=
  ⟨u.val.1,u.val.2,window _ ((D.links.height_le _ _).trans u.2)⟩

theorem disk_views [Fintype V] (window : ∀ t, |t-x.2| ≤ ρ → t ∈ J)
    (here : S.Here x.1) (hr : 0 ≤ ρ) :
    Views S (S.view window) (D.links.origin x hr) ρ := by
  refine ⟨here, fun u => ⟨_,u.2,?_⟩⟩
  exact (D.links.shortest x u.1).in_band (fun t h => window t (h.trans u.2))

/-- Conversely every visit to a band-center path is an ordinary disk
point. In particular the old-chart hypothesis on the disk applies
to the intermediate frontier and sphere witnesses. -/
lemma disk_of_ball {x y : S.Point} (hy : y ∈ ball x ρ) :
    D.links.metric (point x) (point y) ≤ ρ := by
  obtain ⟨_,hr,p⟩ := hy
  exact (D.links.metric_le p.route).trans hr

#print axioms Links.Route.in_band
#print axioms disk_views
#print axioms disk_of_ball
end Contour.Region
end Root
end GNRS.Column
