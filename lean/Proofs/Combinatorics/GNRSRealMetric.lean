import Proofs.Combinatorics.GNRSRealPoints
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Shortest routes in the geometric graph

For fixed origin `x`, first compute the minimum distance to each vertex:
use a shortest vertex walk, allowing either endpoint for the first partial
edge. Extend onto any edge by the minimum via its two endpoints. On the
edge containing `x` in its interior use the direct interval distance.
Tightness ensures that the latter formula agrees at both endpoints.

Each formula is 1-Lipschitz on its closed interval, by Mathlib's
`abs_min_sub_min_le_max` and `abs_abs_sub_abs_le_abs_sub`. Thus every route
bounds the change of this function. Each formula is also attained by a
finite route. This proves all the metric laws, including separation at
arbitrary interior points, before integrating anything along the edges.
-/

noncomputable section
namespace GNRS.Trace.Tight
open SimpleGraph

variable {V : Type*} {G : SimpleGraph V} (T : Tight G) {v w : V}

/-- A coordinate exists precisely for origins in the open interval of
this ordered pair. Vertices always use the via-endpoints formula. -/
def coordinate (x : T.Point) (v w : V) : Option ℝ := by
  classical
  exact match x with
  | .vertex _ => none
  | .inside a b _ _ s _ => if a = v ∧ b = w then some s else none

lemma coordinate_some {x : T.Point} {s : ℝ} (e : G.Adj v w) (up : T.h v < T.h w)
    (hs : T.coordinate x v w = some s) :
    ∃ h : s ∈ Set.Ioo 0 (T.len v w), x = .inside v w e up s h := by
  cases x with
  | vertex => cases hs
  | inside a b _ _ t ht =>
    simp only [coordinate] at hs
    split at hs
    · rename_i hab
      obtain ⟨rfl, rfl⟩ := hab
      obtain rfl := Option.some.inj hs
      exact ⟨ht, rfl⟩
    · cases hs

variable [Fintype V]

/-- Positive edge lengths allow elimination of returns in a vertex walk. -/
lemma attained (v w : V) : ∃ p : G.Walk v w, Signed.Minimizes T.len p :=
  Signed.has_min T.connected T.len (fun r => (Signed.return_pos T.pos r).le) v w

/-- Original weighted distance between two vertices. -/
def vd (v w : V) : ℝ := Signed.cost T.len (T.attained v w).choose

lemma vd_le (p : G.Walk v w) : T.vd v w ≤ Signed.cost T.len p :=
  (T.attained v w).choose_spec p

lemma vd_route (v w : V) : T.Route (.vertex v) (.vertex w) (T.vd v w) :=
  T.walk_route (T.attained v w).choose

lemma vd_self (v : V) : T.vd v v = 0 :=
  le_antisymm (T.vd_le .nil) (T.vd_route v v).nonneg

/-- The height bound rules out a shortcut across a tight edge. -/
lemma vd_edge (e : G.Adj v w) : T.vd v w = T.len v w := by
  apply le_antisymm
  · simpa only [Signed.cost_cons, Signed.cost_nil, add_zero] using T.vd_le (.cons e .nil)
  · rw [T.tight _ _ e, abs_sub_comm]
    exact (T.vd_route v w).height_le

lemma vd_next (u : V) (e : G.Adj v w) : T.vd u w ≤ T.vd u v + T.len v w := by
  have h := T.vd_le ((T.attained u v).choose.append (.cons e .nil))
  rwa [Signed.cost_append, Signed.cost_cons, Signed.cost_nil, add_zero] at h

/-- From an interior point a route to a vertex can first go down or up. -/
def toVertex (x : T.Point) (v : V) : ℝ :=
  match x with
  | .vertex u => T.vd u v
  | .inside a b _ _ s _ =>
    min (s + T.vd a v) (T.len a b - s + T.vd b v)

/-- Appending one edge to either candidate gives a competitor. -/
lemma toVertex_next (x : T.Point) (e : G.Adj v w) :
    T.toVertex x w ≤ T.toVertex x v + T.len v w := by
  cases x with
  | vertex u => exact T.vd_next u e
  | inside a b _ _ s _ =>
    simp only [toVertex, ← min_add_add_right, add_assoc]
    exact min_le_min (add_le_add_right (T.vd_next a e) _)
      (add_le_add_right (T.vd_next b e) _)

/-- Concatenate at whichever endpoint achieves the minimum. -/
lemma toVertex_route (x : T.Point) (v : V) : T.Route x (.vertex v) (T.toVertex x v) := by
  cases x with
  | vertex u => exact T.vd_route u v
  | inside a b e up s hs =>
    have hs' : s ∈ Set.Icc 0 (T.len a b) := ⟨hs.1.le, hs.2.le⟩
    rw [toVertex]
    rcases le_total (s + T.vd a v) (T.len a b - s + T.vd b v) with h | h
    · rw [min_eq_left h, ← T.edge_inside e up hs]
      exact (T.from_left e up hs').reverse.join (T.vd_route a v)
    · rw [min_eq_right h, ← T.edge_inside e up hs]
      exact (T.from_right e up hs').reverse.join (T.vd_route b v)

/-- Distance to the point at time `t` on an uphill edge, with the direct
interval formula for origins on this very edge. -/
def onEdge (x : T.Point) (v w : V) (t : ℝ) : ℝ :=
  match T.coordinate x v w with
  | some s => |s - t|
  | none => min (T.toVertex x v + t) (T.toVertex x w + (T.len v w - t))

/-- The formula fits the lower endpoint. For a source in the open edge,
the detour via the other endpoint is at least as long as the direct path. -/
lemma onEdge_left (x : T.Point) (e : G.Adj v w) (up : T.h v < T.h w) :
    T.onEdge x v w 0 = T.toVertex x v := by
  unfold onEdge
  cases h : T.coordinate x v w with
  | none =>
    have hh := T.toVertex_next x e.symm
    rw [← T.symm e] at hh
    simp only [add_zero, sub_zero, min_eq_left hh]
  | some s =>
    obtain ⟨hs, rfl⟩ := T.coordinate_some e up h
    simp only [sub_zero, abs_of_pos hs.1, toVertex, T.vd_self, add_zero,
      T.vd_edge e.symm, ← T.symm e]
    exact (min_eq_left (by linarith only [hs.2] : s ≤ T.len v w - s + T.len v w)).symm

lemma onEdge_right (x : T.Point) (e : G.Adj v w) (up : T.h v < T.h w) :
    T.onEdge x v w (T.len v w) = T.toVertex x w := by
  unfold onEdge
  cases h : T.coordinate x v w with
  | none => simp only [sub_self, add_zero, min_eq_right (T.toVertex_next x e)]
  | some s =>
    obtain ⟨hs, rfl⟩ := T.coordinate_some e up h
    simp only [abs_sub_comm s, abs_of_pos (sub_pos.mpr hs.2), toVertex, T.vd_self,
      add_zero, T.vd_edge e]
    exact (min_eq_right (by linarith only [hs.1] : T.len v w - s ≤ s + T.len v w)).symm

/-- The two affine distance bounds have slopes `1` and `-1`. Their minimum
remains 1-Lipschitz, even if the favored endpoint changes en route. -/
lemma onEdge_lip (x : T.Point) (v w : V) (s t : ℝ) :
    |T.onEdge x v w s - T.onEdge x v w t| ≤ |s - t| := by
  unfold onEdge
  cases T.coordinate x v w with
  | none =>
    refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)
    · rw [add_sub_add_left_eq_sub]
    · rw [add_sub_add_left_eq_sub, sub_sub_sub_cancel_left, abs_sub_comm]
  | some u =>
    refine (abs_abs_sub_abs_le_abs_sub (u - s) (u - t)).trans ?_
    rw [sub_sub_sub_cancel_left, abs_sub_comm]

/-- Assemble the distance formula at all vertices and all interior points. -/
def distance (x y : T.Point) : ℝ :=
  match y with
  | .vertex v => T.toVertex x v
  | .inside v w _ _ s _ => T.onEdge x v w s

lemma distance_self (x : T.Point) : T.distance x x = 0 := by
  cases x with
  | vertex v => exact T.vd_self v
  | inside v w e up s hs => simp [distance, onEdge, coordinate]

/-- The vertex and interior definitions agree throughout the *closed* edge. -/
lemma distance_edge (x : T.Point) (e : G.Adj v w) (up : T.h v < T.h w) {s : ℝ}
    (hs : s ∈ Set.Icc 0 (T.len v w)) :
    T.distance x (T.edge e up s) = T.onEdge x v w s := by
  rcases hs.1.eq_or_lt with h | h
  · rw [← h, T.edge_left e up le_rfl, T.onEdge_left x e up]
    rfl
  rcases hs.2.eq_or_lt with h' | h'
  · rw [h', T.edge_right e up le_rfl, T.onEdge_right x e up]
    rfl
  rw [T.edge_inside e up ⟨h, h'⟩]
  rfl

/-- A shortest route either stays in one edge or arrives through an
endpoint after following a shortest route to that vertex. -/
lemma distance_route (x y : T.Point) : T.Route x y (T.distance x y) := by
  cases y with
  | vertex v => exact T.toVertex_route x v
  | inside v w e up t ht =>
    have ht' : t ∈ Set.Icc 0 (T.len v w) := ⟨ht.1.le, ht.2.le⟩
    rw [distance, ← T.edge_inside e up ht, onEdge]
    cases h : T.coordinate x v w with
    | none =>
      rcases le_total (T.toVertex x v + t) (T.toVertex x w + (T.len v w - t)) with h' | h'
      · exact (min_eq_left h').symm ▸ (T.toVertex_route x v).join (T.from_left e up ht')
      · exact (min_eq_right h').symm ▸ (T.toVertex_route x w).join (T.from_right e up ht')
    | some s =>
      obtain ⟨hs, rfl⟩ := T.coordinate_some e up h
      rw [← T.edge_inside e up hs]
      exact .step e up ⟨hs.1.le, hs.2.le⟩ ht'

/-- Telescope the interval bound. Even routes with arbitrary interior
turns cannot beat the candidate distance. -/
lemma distance_change (x : T.Point) {y z : T.Point} {l : ℝ} (p : T.Route y z l) :
    |T.distance x y - T.distance x z| ≤ l := by
  induction p with
  | stop y => simp
  | step e up hs ht =>
    rw [T.distance_edge x e up hs, T.distance_edge x e up ht]
    exact T.onEdge_lip _ _ _ _ _
  | join _ _ h k => exact (abs_sub_le _ _ _).trans (add_le_add h k)

lemma distance_le {x y : T.Point} {l : ℝ} (p : T.Route x y l) :
    T.distance x y ≤ l := by
  have h := T.distance_change x p
  rw [T.distance_self, zero_sub, abs_neg] at h
  exact (le_abs_self _).trans h

/-- The asserted distances are attained. Reversal and concatenation of
the witnesses suffice for symmetry and the triangle inequality. -/
instance metric : MetricSpace T.Point where
  dist := T.distance
  dist_self := T.distance_self
  dist_comm x y := le_antisymm (T.distance_le (T.distance_route y x).reverse)
    (T.distance_le (T.distance_route x y).reverse)
  dist_triangle x y z := T.distance_le ((T.distance_route x y).join (T.distance_route y z))
  eq_of_dist_eq_zero {x y} := (T.distance_route x y).eq_of_zero

/-- The metric on a closed edge agrees exactly with the original parameter. -/
lemma edge_dist (e : G.Adj v w) (up : T.h v < T.h w) {s t : ℝ}
    (hs : s ∈ Set.Icc 0 (T.len v w)) (ht : t ∈ Set.Icc 0 (T.len v w)) :
    dist (T.edge e up s) (T.edge e up t) = |s - t| := by
  apply le_antisymm (T.distance_le (.step e up hs ht))
  have h := (T.distance_route (T.edge e up s) (T.edge e up t)).height_le
  rwa [T.edge_height e up hs, T.edge_height e up ht, add_sub_add_left_eq_sub] at h

#print axioms coordinate_some
#print axioms attained
#print axioms vd_le
#print axioms vd_route
#print axioms vd_self
#print axioms vd_edge
#print axioms vd_next
#print axioms toVertex_next
#print axioms toVertex_route
#print axioms onEdge_left
#print axioms onEdge_right
#print axioms onEdge_lip
#print axioms distance_self
#print axioms distance_edge
#print axioms distance_route
#print axioms distance_change
#print axioms distance_le
#print axioms metric
#print axioms edge_dist

end GNRS.Trace.Tight
