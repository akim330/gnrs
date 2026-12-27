import Proofs.Combinatorics.GNRSProblem

/-!
# Radial paths and active components on the original graph

In §3.2 of `Papers/gnrs-article.tex` we only need geodesics *between
vertices*. Each edge lifts to two ascending segments meeting at its
height maximum, possibly with one segment of length zero. See the
realization in `Research/Sources/OpenAI-Planar/build/sections/geometry.tex`.
Consequently if both endpoints are active, the two segments connect
them through active points. We can propagate the component name on
an ordinary vertex walk, without taking a union over its interior.

Mathlib's `SimpleGraph.Walk.mem_support_iff_exists_append` splits a
walk at any given vertex. The weighted distance and the existence
of minimizers are from `GNRSProblem`. No planarity assumption is
needed for the arguments here.
-/

noncomputable section
namespace GNRS.Column
open SimpleGraph Problem

variable {V C : Type*} {G : SimpleGraph V} {l : V → V → ℝ} {x y z : V}

/-- An active walk cannot change component name when consecutive
active vertices agree. No name is required to be unique on inactive
vertices. -/
theorem component_along (active : V → Prop) (component : V → C)
    (adj : ∀ u v, G.Adj u v → active u → active v → component u = component v)
    (p : G.Walk x y) (onPath : ∀ v ∈ p.support, active v) :
    component x = component y := by
  induction p with
  | nil => rfl
  | cons e q ih =>
    have tail : ∀ v ∈ q.support, active v :=
      fun v hv => onPath v (q.support_subset_support_cons e hv)
    exact (adj _ _ e (onPath _ (q.cons e).start_mem_support)
      (tail _ q.start_mem_support)).trans (ih tail)

variable [Fintype V]

/-- The height deficit to any intermediate vertex of a shortest walk
is bounded by the deficit to its end. The triangle inequality from the
root accounts for the entire remaining length. -/
theorem slack_on_shortest (gc : G.Connected) (hl : Lengths G l) (o : V)
    {p : G.Walk x y} (hp : Signed.Minimizes l p) (hz : z ∈ p.support) :
    distance G l x z + distance G l o x - distance G l o z ≤
      distance G l x y + distance G l o x - distance G l o y := by
  obtain ⟨q, r, h⟩ := Walk.mem_support_iff_exists_append.mp hz
  rw [distance_eq hp, h, Signed.cost_append]
  linarith only [hl.dist_le gc q, hl.dist_le gc r, hl.triangle gc o z y]

/-- Outside one detector at `x`, activation propagates simultaneously
to every endpoint of directed distance at most `a`. This includes
`a = 0`. Only vertices in the ordinary ball need the detector. The
remaining vertices of a geodesic are steep relative to its start. -/
theorem component_of_small_slack (gc : G.Connected) (hl : Lengths G l) (o : V)
    (active : V → Prop) (component : V → C)
    (adj : ∀ u v, G.Adj u v → active u → active v → component u = component v)
    (steep : ∀ u v, distance G l u v / 2 ≤ distance G l o v - distance G l o u →
      active u → active v)
    (x y : V) (a : ℝ) (_ha : 0 ≤ a)
    (ball : ∀ z, distance G l x z ≤ 2 * a → active x → active z)
    (hxy : distance G l x y + distance G l o x - distance G l o y ≤ a)
    (hx : active x) : active y ∧ component x = component y := by
  obtain ⟨p, hp⟩ := hl.shortest gc x y
  have onPath (v : V) (hv : v ∈ p.support) : active v := by
    rcases le_or_gt (distance G l x v) (2 * a) with near | far
    · exact ball v near hx
    · refine steep x v ?_ hx
      linarith only [far, (slack_on_shortest gc hl o hp hv).trans hxy]
  exact ⟨onPath y p.end_mem_support, component_along active component adj p onPath⟩

/-- Every shortest walk from the root is ascending. A label active
at the root therefore gives one common component, with no detector
hypothesis even at radius zero. -/
theorem component_from_root (gc : G.Connected) (hl : Lengths G l) (o : V)
    (active : V → Prop) (component : V → C)
    (adj : ∀ u v, G.Adj u v → active u → active v → component u = component v)
    (steep : ∀ u v, distance G l u v / 2 ≤ distance G l o v - distance G l o u →
      active u → active v)
    (ho : active o) (y : V) : active y ∧ component o = component y := by
  refine component_of_small_slack gc hl o active component adj steep o y 0 le_rfl ?_ ?_ ho
  · intro z _
    exact steep o z (by rw [hl.dist_zero gc]; linarith only [hl.dist_nonneg gc o z])
  · simp [hl.dist_zero gc]

#print axioms component_along
#print axioms slack_on_shortest
#print axioms component_of_small_slack
#print axioms component_from_root

end GNRS.Column
