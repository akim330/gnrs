import Proofs.Combinatorics.SignedPotential

/-!
# Points and finite routes on a tight weighted graph

In §1 of `Research/GNRSChangingLengths.md`, edges have positive length
equal to the absolute height increment. Thus each edge has a distinguished
uphill orientation. Store its open interval just once, and use the original
vertices at the ends. Arbitrary finite concatenations of subintervals,
traversed in either direction, will determine the metric.

Mathlib's `SimpleGraph.Walk` records the vertex walks. Its graph distance
counts edges, so we use `GNRS.Signed.cost` for the given real lengths.
-/

noncomputable section
namespace GNRS.Trace
open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- Data on a connected simple graph before forming its metric realization.
The values of `len` on nonedges play no role. -/
structure Tight (G : SimpleGraph V) where
  connected : G.Connected
  len : V → V → ℝ
  h : V → ℝ
  pos : ∀ v w, G.Adj v w → 0 < len v w
  tight : ∀ v w, G.Adj v w → len v w = |h w - h v|

namespace Tight
variable (T : Tight G) {v w : V}

lemma symm (e : G.Adj v w) : T.len v w = T.len w v := by
  rw [T.tight _ _ e, T.tight _ _ e.symm, abs_sub_comm]

lemma rise (e : G.Adj v w) (up : T.h v < T.h w) : T.len v w = T.h w - T.h v := by
  rw [T.tight _ _ e, abs_of_pos (sub_pos.mpr up)]

/-- In particular an edge with nonincreasing height is strictly downhill. -/
lemma down (e : G.Adj v w) (hu : ¬ T.h v < T.h w) : T.h w < T.h v := by
  refine lt_of_le_of_ne (le_of_not_gt hu) ?_
  intro he
  have hp := T.pos v w e
  rw [T.tight _ _ e, he, sub_self, abs_zero] at hp
  exact lt_irrefl _ hp

/-- Open interval coordinates are identified only if both ordered endpoints
and the arclength from the lower endpoint agree. -/
inductive Point where
  | vertex (v : V)
  | inside (v w : V) (e : G.Adj v w) (up : T.h v < T.h w)
      (s : ℝ) (hs : s ∈ Set.Ioo 0 (T.len v w))

/-- Interpolate the height with unit slope in the stored coordinates. -/
def height : T.Point → ℝ
  | .vertex v => T.h v
  | .inside v _ _ _ s _ => T.h v + s

/-- The uphill chart, extended constantly beyond both endpoints. -/
def edge (e : G.Adj v w) (up : T.h v < T.h w) (s : ℝ) : T.Point :=
  if hs : s ∈ Set.Ioo 0 (T.len v w) then .inside v w e up s hs
  else if s ≤ 0 then .vertex v else .vertex w

lemma edge_inside (e : G.Adj v w) (up : T.h v < T.h w) {s : ℝ}
    (hs : s ∈ Set.Ioo 0 (T.len v w)) :
    T.edge e up s = .inside v w e up s hs := by
  rw [edge, dite_eq_left hs]

lemma edge_left (e : G.Adj v w) (up : T.h v < T.h w) {s : ℝ} (hs : s ≤ 0) :
    T.edge e up s = .vertex v := by
  rw [edge, dite_eq_right (fun h => hs.not_gt h.1), ite_eq_left hs]

lemma edge_right (e : G.Adj v w) (up : T.h v < T.h w) {s : ℝ} (hs : T.len v w ≤ s) :
    T.edge e up s = .vertex w := by
  rw [edge, dite_eq_right (fun h => hs.not_gt h.2), ite_eq_right ((T.pos _ _ e).trans_le hs).not_ge]

/-- The endpoint case uses tightness of the input lengths. -/
lemma edge_height (e : G.Adj v w) (up : T.h v < T.h w) {s : ℝ}
    (hs : s ∈ Set.Icc 0 (T.len v w)) : T.height (T.edge e up s) = T.h v + s := by
  rcases hs.1.eq_or_lt with h | h
  · rw [T.edge_left e up h.ge, ← h, add_zero]
    rfl
  rcases hs.2.eq_or_lt with h' | h'
  · rw [T.edge_right e up h'.ge, h', T.rise e up, add_sub_cancel]
    rfl
  rw [T.edge_inside e up ⟨h, h'⟩]
  rfl

/-- Routes specify their two endpoints and their total real length.
A step can traverse an arbitrary subinterval backwards, so no subdivision
has to be chosen in advance. -/
inductive Route : T.Point → T.Point → ℝ → Prop where
  | stop (x : T.Point) : Route x x 0
  | step {v w : V} (e : G.Adj v w) (up : T.h v < T.h w) {s t : ℝ}
      (hs : s ∈ Set.Icc 0 (T.len v w)) (ht : t ∈ Set.Icc 0 (T.len v w)) :
      Route (T.edge e up s) (T.edge e up t) |s - t|
  | join {x y z : T.Point} {a b : ℝ} :
      Route x y a → Route y z b → Route x z (a + b)

namespace Route
variable {T} {x y : T.Point} {l : ℝ}

lemma reverse (p : T.Route x y l) : T.Route y x l := by
  induction p with
  | stop z => exact .stop z
  | step e up hs ht =>
    rw [abs_sub_comm]
    exact .step e up ht hs
  | join _ _ p q =>
    rw [add_comm]
    exact q.join p

/-- Triangle inequality on the real line bounds the height increment
along any concatenation. This also gives nonnegativity of its length. -/
lemma height_le (p : T.Route x y l) : |T.height x - T.height y| ≤ l := by
  induction p with
  | stop z => simp
  | step e up hs ht =>
    rw [T.edge_height e up hs, T.edge_height e up ht, add_sub_add_left_eq_sub]
  | join _ _ p q => exact (abs_sub_le _ _ _).trans (add_le_add p q)

lemma nonneg (p : T.Route x y l) : 0 ≤ l := (abs_nonneg _).trans p.height_le

/-- Even when several vertices have the same height, a zero-length route
cannot join different points. Both lengths at every join must vanish. -/
lemma eq_of_zero (p : T.Route x y l) (h : l = 0) : x = y := by
  induction p with
  | stop z => rfl
  | step e up _ _ =>
    exact congrArg (T.edge e up) (sub_eq_zero.mp (abs_eq_zero.mp h))
  | join a b p q =>
    obtain ⟨ha, hb⟩ := (add_eq_zero_iff_of_nonneg a.nonneg b.nonneg).mp h
    exact (p ha).trans (q hb)

end Route

/-- A partial edge from the lower vertex to a point at parameter `s`. -/
lemma from_left (e : G.Adj v w) (up : T.h v < T.h w) {s : ℝ}
    (hs : s ∈ Set.Icc 0 (T.len v w)) : T.Route (.vertex v) (T.edge e up s) s := by
  have p := Route.step e up (show (0 : ℝ) ∈ Set.Icc 0 (T.len v w) from
    ⟨le_rfl, (T.pos _ _ e).le⟩) hs
  rwa [T.edge_left e up le_rfl, zero_sub, abs_neg, abs_of_nonneg hs.1] at p

/-- A partial edge starting instead at the upper endpoint. -/
lemma from_right (e : G.Adj v w) (up : T.h v < T.h w) {s : ℝ}
    (hs : s ∈ Set.Icc 0 (T.len v w)) :
    T.Route (.vertex w) (T.edge e up s) (T.len v w - s) := by
  have p := Route.step e up (show T.len v w ∈ Set.Icc 0 (T.len v w) from
    ⟨(T.pos _ _ e).le, le_rfl⟩) hs
  rwa [T.edge_right e up le_rfl, abs_of_nonneg (sub_nonneg.mpr hs.2)] at p

lemma edge_route (e : G.Adj v w) : T.Route (.vertex v) (.vertex w) (T.len v w) := by
  by_cases up : T.h v < T.h w
  · have p := T.from_left e up ⟨(T.pos _ _ e).le, le_rfl⟩
    rwa [T.edge_right e up le_rfl] at p
  · have p := T.from_left e.symm (T.down e up) ⟨(T.pos _ _ e.symm).le, le_rfl⟩
    rw [T.edge_right e.symm _ le_rfl, ← T.symm e] at p
    exact p.reverse

/-- Every ordinary graph walk has a route of precisely its weighted length. -/
lemma walk_route (p : G.Walk v w) :
    T.Route (.vertex v) (.vertex w) (Signed.cost T.len p) := by
  induction p with
  | nil => exact .stop _
  | cons e _ ih => exact (T.edge_route e).join ih

#print axioms symm
#print axioms rise
#print axioms down
#print axioms edge_inside
#print axioms edge_left
#print axioms edge_right
#print axioms edge_height
#print axioms Route.reverse
#print axioms Route.height_le
#print axioms Route.nonneg
#print axioms Route.eq_of_zero
#print axioms from_left
#print axioms from_right
#print axioms edge_route
#print axioms walk_route

end Tight
end GNRS.Trace
