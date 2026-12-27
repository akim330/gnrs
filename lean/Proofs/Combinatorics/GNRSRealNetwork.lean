import Proofs.Combinatorics.GNRSRealMetric
import Proofs.Combinatorics.GNRSEdgeWalks

/-!
# A geodesic network from a finite connected tight graph

Give each orientation of an edge a map on all of ℝ, kept constant off
the edge interval. Mathlib's `LipschitzWith.projIcc` handles this extension.
A route of minimum length supplies a finite concatenation of the very
pieces used for the signed cost in §6 of `Research/GNRSChangingLengths.md`.
No geodesic or metric realization hypothesis is imposed on the input.
-/

noncomputable section
namespace GNRS.Trace.Tight
open SimpleGraph

variable {V : Type*} {G : SimpleGraph V} (T : Tight G) {v w : V}

/-- Both orientations use the same open interval. At a nonedge the map
is unused and can be taken constant at its first vertex. -/
def path (v w : V) (t : ℝ) : T.Point := by
  classical
  exact if e : G.Adj v w then
    if up : T.h v < T.h w then T.edge e up t
    else T.edge e.symm (T.down e up) (T.len v w - t)
  else .vertex v

lemma path_up (e : G.Adj v w) (up : T.h v < T.h w) (t : ℝ) :
    T.path v w t = T.edge e up t := by
  rw [path, dite_eq_left e, dite_eq_left up]

lemma path_down (e : G.Adj v w) (down : T.h w < T.h v) (t : ℝ) :
    T.path v w t = T.edge e.symm down (T.len v w - t) := by
  rw [path, dite_eq_left e, dite_eq_right down.not_gt]

lemma path_start (e : G.Adj v w) : T.path v w 0 = .vertex v := by
  by_cases up : T.h v < T.h w
  · rw [T.path_up e up, T.edge_left e up le_rfl]
  · rw [T.path_down e (T.down e up), sub_zero, T.symm e, T.edge_right e.symm _ le_rfl]

lemma path_reverse (e : G.Adj v w) (t : ℝ) :
    T.path v w t = T.path w v (T.len v w - t) := by
  by_cases up : T.h v < T.h w
  · rw [T.path_up e up, T.path_down e.symm up, ← T.symm e, sub_sub_cancel]
  · rw [T.path_down e (T.down e up), T.path_up e.symm (T.down e up)]

lemma path_finish (e : G.Adj v w) : T.path v w (T.len v w) = .vertex w := by
  rw [T.path_reverse e, sub_self, T.path_start e.symm]

lemma path_interior (e : G.Adj v w) {t : ℝ} (ht : t ∈ Set.Ioo 0 (T.len v w)) (u : V) :
    T.path v w t ≠ .vertex u := by
  by_cases up : T.h v < T.h w
  · rw [T.path_up e up, T.edge_inside e up ht]
    exact fun h => nomatch h
  · have hs : T.len v w - t ∈ Set.Ioo 0 (T.len w v) := by
      rw [← T.symm e]
      exact ⟨sub_pos.mpr ht.2, sub_lt_self _ ht.1⟩
    rw [T.path_down e (T.down e up), T.edge_inside e.symm _ hs]
    exact fun h => nomatch h

/-- Equality of two interior points in uphill coordinates determines
the edge and the parameter, by injectivity of the constructor. -/
lemma path_disjoint {u z : V} (e : G.Adj v w) (f : G.Adj u z)
    (up : T.h v < T.h w) (up' : T.h u < T.h z) {t s : ℝ}
    (ht : t ∈ Set.Ioo 0 (T.len v w)) (hs : s ∈ Set.Ioo 0 (T.len u z))
    (he : T.path v w t = T.path u z s) : v = u ∧ w = z ∧ t = s := by
  rw [T.path_up e up, T.path_up f up', T.edge_inside e up ht, T.edge_inside f up' hs] at he
  cases he
  exact ⟨rfl, rfl, rfl⟩

lemma path_slope (e : G.Adj v w) {t : ℝ} (ht : t ∈ Set.Icc 0 (T.len v w)) :
    T.height (T.path v w t) - T.h v = if T.h v < T.h w then t else -t := by
  by_cases up : T.h v < T.h w
  · rw [ite_eq_left up, T.path_up e up, T.edge_height e up ht, add_sub_cancel_left]
  · have hs : T.len v w - t ∈ Set.Icc 0 (T.len w v) := by
      rw [← T.symm e]
      exact ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
    rw [ite_eq_right up, T.path_down e (T.down e up), T.edge_height e.symm _ hs,
      T.symm e, T.rise e.symm (T.down e up)]
    ring

/-- Constant continuation agrees with projecting into the closed interval. -/
lemma edge_proj (e : G.Adj v w) (up : T.h v < T.h w) (t : ℝ) :
    T.edge e up (Set.projIcc 0 (T.len v w) (T.pos _ _ e).le t) = T.edge e up t := by
  rcases le_total t 0 with h | h
  · rw [Set.projIcc_of_le_left _ h, T.edge_left e up h]
    exact T.edge_left e up le_rfl
  rcases le_total (T.len v w) t with h' | h'
  · rw [Set.projIcc_of_right_le _ h', T.edge_right e up h']
    exact T.edge_right e up le_rfl
  rw [Set.projIcc_of_mem _ (show t ∈ Set.Icc 0 (T.len v w) from ⟨h,h'⟩)]

variable [Fintype V]

/-- The closed interval is isometric, and projection cannot increase distance. -/
lemma edge_lip (e : G.Adj v w) (up : T.h v < T.h w) : LipschitzWith 1 (T.edge e up) := by
  apply LipschitzWith.of_dist_le_mul
  intro s t
  let q := Set.projIcc 0 (T.len v w) (T.pos _ _ e).le
  rw [← T.edge_proj e up s, ← T.edge_proj e up t,
    T.edge_dist e up (q s).property (q t).property]
  exact (LipschitzWith.projIcc (T.pos _ _ e).le).dist_le_mul s t

lemma path_lip (e : G.Adj v w) : LipschitzWith 1 (T.path v w) := by
  apply LipschitzWith.of_dist_le_mul
  intro s t
  by_cases up : T.h v < T.h w
  · rw [T.path_up e up, T.path_up e up]
    exact (T.edge_lip e up).dist_le_mul s t
  · rw [T.path_down e (T.down e up), T.path_down e (T.down e up)]
    refine ((T.edge_lip e.symm (T.down e up)).dist_le_mul _ _).trans ?_
    rw [Real.dist_eq, sub_sub_sub_cancel_left, abs_sub_comm, Real.dist_eq]

/-- The original lengths and heights on vertices are preserved by definition. -/
def network : Network T.Point V G where
  pt := .vertex
  injective := fun _ _ he => Point.vertex.inj he
  h := T.height
  len := T.len
  pos := T.pos
  tight := T.tight
  path := T.path
  lip := fun _ _ e => T.path_lip e
  start := fun _ _ e => T.path_start e
  finish := fun _ _ e => T.path_finish e
  reverse := fun _ _ e t _ => T.path_reverse e t
  interior := fun _ _ e _ ht => T.path_interior e ht
  disjoint := fun _ _ _ _ e f up up' _ ht _ hs => T.path_disjoint e f up up' ht hs
  slope := fun _ _ e _ ht => T.path_slope e ht

/-- In particular, the original height is a contraction on the entire
geometric graph, including points on different open edges. -/
theorem lipschitz : LipschitzWith 1 T.network.h := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_one, one_mul, Real.dist_eq]
  exact (T.distance_route x y).height_le

/-- Distances of vertices equal the cost of a minimizing graph walk.
In particular partial edges introduce no shortcut at the vertices. -/
theorem vertex_dist (v w : V) :
    ∃ p : G.Walk v w, Signed.Minimizes T.len p ∧
      dist (T.network.pt v) (T.network.pt w) = Signed.cost T.len p :=
  ⟨(T.attained v w).choose, (T.attained v w).choose_spec, rfl⟩

/-- Realize each subinterval as a forward piece of the appropriate directed
copy of its edge. The reverse copy has coordinates `len - s` and `len - t`. -/
lemma trace_step (e : G.Adj v w) (up : T.h v < T.h w) {s t : ℝ}
    (hs : s ∈ Set.Icc 0 (T.len v w)) (ht : t ∈ Set.Icc 0 (T.len v w)) :
    ∃ p : Data T.Point, Valid T.network.Piece p ∧
      p.src = T.edge e up s ∧ p.dst = T.edge e up t ∧ p.len = |s - t| := by
  rcases le_total s t with h | h
  · refine ⟨arc (T.path v w) (T.path_lip e) (T.network.rate v w) s t,
      .step ⟨v, w, e, s, t, hs.1, h, ht.2, rfl⟩, T.path_up e up s, T.path_up e up t, ?_⟩
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
    rfl
  · refine ⟨arc (T.path w v) (T.path_lip e.symm) (T.network.rate w v)
        (T.len v w - s) (T.len v w - t),
      .step ⟨w, v, e.symm, _, _, sub_nonneg.mpr hs.2, sub_le_sub_left h _,
        (sub_le_self _ ht.1).trans (T.symm e).le, rfl⟩, ?_, ?_, ?_⟩
    · exact (T.path_reverse e s).symm.trans (T.path_up e up s)
    · exact (T.path_reverse e t).symm.trans (T.path_up e up t)
    · exact (sub_sub_sub_cancel_left _ _ _).trans (abs_of_nonneg (sub_nonneg.mpr h)).symm

/-- Joining traces preserves length even when the meeting point is interior. -/
lemma trace_route {x y : T.Point} {l : ℝ} (q : T.Route x y l) :
    ∃ p : Data T.Point, Valid T.network.Piece p ∧ p.src = x ∧ p.dst = y ∧ p.len = l := by
  induction q with
  | stop x => exact ⟨Data.stop x, .stop x, rfl, rfl, rfl⟩
  | step e up hs ht => exact T.trace_step e up hs ht
  | join _ _ a b =>
    obtain ⟨p, hp, hp₁, hp₂, hp₃⟩ := a
    obtain ⟨q, hq, hq₁, hq₂, hq₃⟩ := b
    exact ⟨p.join q, hp.join hq (hp₂.trans hq₁.symm), hp₁, hq₂,
      congrArg₂ (· + ·) hp₃ hq₃⟩

/-- The original metric admits shortest concatenations between every pair
of points, with exactly the signed-cost walk system used by the selection
and potential theorems. -/
theorem geodesic : Geodesic T.network.Piece :=
  fun x y => T.trace_route (T.distance_route x y)

#print axioms path_up
#print axioms path_down
#print axioms path_start
#print axioms path_reverse
#print axioms path_finish
#print axioms path_interior
#print axioms path_disjoint
#print axioms path_slope
#print axioms edge_proj
#print axioms edge_lip
#print axioms path_lip
#print axioms network
#print axioms lipschitz
#print axioms vertex_dist
#print axioms trace_step
#print axioms trace_route
#print axioms geodesic

end GNRS.Trace.Tight
