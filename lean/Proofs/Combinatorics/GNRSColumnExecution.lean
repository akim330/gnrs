import Proofs.Combinatorics.GNRSColumnDirected
import Proofs.Combinatorics.GNRSColumnChartMass

/-!
# The law of one execution of one system

The histories in Appendix A compare only finite changes of activity.
For adjacent vertices the two active components agree whenever both
vertices are active. Thus their two directed losses give precisely the
signed change of unrefined activity. Each loss is bounded by one arm
of the edge. A walk now telescopes the signed differences and bounds
the cost by its length. No drawing or separation hypothesis is used.
-/

noncomputable section
namespace GNRS.Column
open MeasureTheory SimpleGraph Problem Trace Assembly

variable {V Ω : Type*} [MeasurableSpace Ω] {G : SimpleGraph V}
  {l : V → V → ℝ} {o : V}

/-- Three properties that hold separately in each execution. Separation
requires the actual weights of the schedules and is treated later. -/
structure Controlled (d : V → V → ℝ) (H : V → ℝ) (L : Law V) : Prop where
  /-- Signed increments equal differences of the given height. -/
  height : ∀ x y, L.oneMass x - L.oneMass y = H x - H y
  /-- Nonexpansion holds before averaging. -/
  upper : ∀ x y, L.cost x y ≤ d x y
  /-- A single row is charged at most once for all the possible targets. -/
  union : DirectedVariation L d H Set.univ 6

namespace System
variable {A : System V Ω}

/-- The unrefined activity set, possibly of infinite measure. -/
def onSet (A : System V Ω) (x : V) := {ω | A.active ω x}

/-- The local data of a column execution used below. Each vertex and
edge maximum has a finite update history starting in one common chart.
The two arms may have unequal lengths, including zero. -/
structure Recorded (A : System V Ω) (G : SimpleGraph V) (l : V → V → ℝ) (o : V) where
  /-- The common original height coordinate. -/
  start : Chart A.μ
  /-- Threshold history of each vertex in the chosen execution. -/
  vertex : ∀ x, History A.μ (distance G l o x) (start.region (distance G l o x) 0) (A.onSet x)
  /-- Ascending from either end to the edge maximum preserves activity. -/
  tip : ∀ x y, G.Adj x y → ∃ (t : ℝ) (T : Set Ω),
    2 * t = l x y + distance G l o x + distance G l o y ∧
    History A.μ t (start.region t 0) T ∧ A.onSet x ⊆ T ∧ A.onSet y ⊆ T
  /-- Active edge arms meet in one component. -/
  linked : A.Linked G
  /-- One common comparison for every ordinary ball. -/
  compared : A.Compared (distance G l) (distance G l o)

/-- Along an edge the only possible loss is an inactive terminal vertex. -/
lemma loss_edge (h : A.Linked G) {x y : V} (e : G.Adj x y) :
    A.loss x {y} = A.onSet x \ A.onSet y := by
  ext ω
  simp only [loss, Set.mem_ofPred_eq, Set.mem_singleton_iff, exists_eq_left, Set.mem_sdiff]
  exact ⟨fun k => ⟨k.1, fun hy => k.2 (h ω x y e k.1 hy)⟩,
    fun k => ⟨k.1, fun hxy => k.2 (A.trans (A.symm hxy) hxy)⟩⟩

namespace Recorded
variable (R : A.Recorded G l o)

include R in
/-- All losses to y lie in the activity gained from y to the tip.
The bound is also valid if the tip and y have equal height. -/
lemma arm {x y : V} (e : G.Adj x y) {t : ℝ} {T : Set Ω}
    (hist : History A.μ t (R.start.region t 0) T)
    (hx : A.onSet x ⊆ T) (hy : A.onSet y ⊆ T) (ht : distance G l o y ≤ t) :
    A.μ (A.loss x {y}) ≠ ⊤ ∧ A.drop x y ≤ t - distance G l o y := by
  have sub : A.loss x {y} ⊆ T \ A.onSet y := by
    rw [loss_edge R.linked e]
    exact Set.sdiff_subset_sdiff hx (Set.Subset.refl _)
  have h := measure_mono (μ := A.μ) sub
  rw [History.vertical R.start (R.vertex y) hist hy] at h
  refine ⟨ne_of_lt (h.trans_lt ENNReal.ofReal_lt_top), ?_⟩
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq
    (ENNReal.toReal_ofReal (sub_nonneg.mpr ht))

variable [Fintype V]

include R in
/-- Combining the two arms gives the sharp upper bound on each edge.
For the signed difference, compare through the initial chart. -/
theorem edge (gc : G.Connected) (hl : Lengths G l) {x y : V} (e : G.Adj x y) :
    A.law.oneMass x - A.law.oneMass y = distance G l o x - distance G l o y ∧
    A.law.cost x y ≤ l x y := by
  obtain ⟨t, T, eq, hist, hx, hy⟩ := R.tip x y e
  have dx := hl.dist_le_edge gc e
  have dy := hl.dist_le_edge gc e.symm
  rw [hl.symm _ _ e.symm] at dy
  obtain ⟨fx, bx⟩ := R.arm e hist hx hy (by linarith only [dx, eq, hl.triangle gc o x y])
  obtain ⟨fy, by'⟩ := R.arm e.symm hist hy hx (by linarith only [dy, eq, hl.triangle gc o y x])
  obtain ⟨hm, hc⟩ := A.pair x y fx fy
  refine ⟨hm.trans ?_, by linarith only [bx, by', eq, hc]⟩
  rw [drop, drop, loss_edge R.linked e, loss_edge R.linked e.symm]
  have change := ((R.vertex y).balanced.reverse.trans
    (R.start.increment (distance G l o y) 0 (distance G l o x) 0)).trans (R.vertex x).balanced
  simpa using change.net

include R in
/-- Telescope over any walk, with repeated visits allowed. -/
theorem height_walk (gc : G.Connected) (hl : Lengths G l) {x y : V} (q : G.Walk x y) :
    A.law.oneMass x - A.law.oneMass y = distance G l o x - distance G l o y := by
  induction q with
  | nil => simp
  | cons e _ ih => linarith only [ih, (R.edge gc hl e).1]

include R in
/-- All three estimates in one finite law, prior to using separation. -/
theorem controlled (gc : G.Connected) (hl : Lengths G l) :
    Controlled (distance G l) (distance G l o) A.law := by
  refine ⟨?_, ?_, A.directed gc hl o R.linked R.compared⟩
  · intro x y
    obtain ⟨p, _⟩ := hl.shortest gc x y
    exact R.height_walk gc hl p
  · intro x y
    obtain ⟨p, hp⟩ := hl.shortest gc x y
    rw [distance_eq hp]
    exact along_walk A.law.cost_self A.law.triangle (fun _ _ e => (R.edge gc hl e).2) p

#print axioms loss_edge
#print axioms arm
#print axioms edge
#print axioms height_walk
#print axioms controlled

end Recorded
end System
end GNRS.Column
