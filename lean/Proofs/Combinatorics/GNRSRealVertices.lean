import Proofs.Combinatorics.GNRSEdgeWalks

/-!
# Recovering vertex distances from geodesic networks

A geodesic network cannot give shorter distances between vertices than
the graph it realizes. To see this, add the height reward to any function
whose drops on edges are bounded by their lengths. This makes it feasible
for the signed cost at density one. Extend across all partial edges by
`Network.extend_with_vertices`; the extra reward then cancels exactly.

This also forces the vertex graph to be preconnected, by considering
arbitrarily large constants on one connected component. We will apply
both conclusions after introducing finite subdivisions.
-/

noncomputable section
namespace GNRS.Trace.Network
open SimpleGraph

variable {V X : Type*} [MetricSpace X] {G : SimpleGraph V} (N : Network X V G)

/-- A signed upper bound on vertex potential drops controls the signed
cost of every trace from one vertex to another, including interior turns. -/
theorem potential_trace (f : C(X, ℝ)) (hf : ∀ x, 0 < f x) (P : V → ℝ)
    (hp : ∀ v w, G.Adj v w → P v ≤ Signed.signed N.height (N.length f) v w + P w)
    {v w : V} {p : Data X} (h : Valid N.Piece p) (ha : p.src = N.pt v)
    (hb : p.dst = N.pt w) : P v ≤ p.cost f + P w := by
  obtain ⟨F, h₀, hF⟩ := N.extend_with_vertices f hf P hp
  suffices F p.src ≤ p.cost f + F p.dst by
    rwa [ha, hb, h₀, h₀] at this
  clear ha hb
  induction h with
  | stop x => simp [Data.cost, Data.stop]
  | step h =>
    obtain ⟨u, z, e, s, t, hs, hst, ht, rfl⟩ := h
    rw [arc_cost]
    exact hF u z e s t hs hst ht
  | join _ _ he a b =>
    simp only [Data.join, Data.cost, LinearMap.sub_apply, LinearMap.add_apply] at *
    rw [he] at a
    linarith only [a, b]

/-- At unit density the signed cost is ordinary length minus the
increment of the reward. This is the one-edge version. -/
lemma unit_signed (v w : V) (e : G.Adj v w) :
    Signed.signed N.height (N.length 1) v w =
      N.len v w - (N.reward (N.pt w) - N.reward (N.pt v)) := by
  have hl : N.length 1 v w = N.len v w := by
    simp [length, intervalIntegral.integral_const]
  rw [Signed.signed, hl]
  unfold height reward
  split
  · rename_i up
    rw [N.tight v w e, abs_of_pos (sub_pos.mpr up)]
    ring
  · rename_i down
    rw [N.tight v w e, abs_of_nonpos (sub_nonpos.mpr (le_of_not_gt down))]
    ring

/-- Edgewise constraints are sufficient to control the drop on any pair
in the ambient metric when shortest traces are available. -/
theorem vertex_bound (hg : Geodesic N.Piece) (P : V → ℝ)
    (hp : ∀ v w, G.Adj v w → P v ≤ N.len v w + P w) (v w : V) :
    P v ≤ dist (N.pt v) (N.pt w) + P w := by
  let Q := fun x => P x + N.reward (N.pt x)
  have hQ : ∀ x y, G.Adj x y →
      Q x ≤ Signed.signed N.height (N.length 1) x y + Q y := by
    intro x y e
    rw [N.unit_signed x y e]
    unfold Q
    linarith only [hp x y e]
  obtain ⟨p, h, ha, hb, hl⟩ := hg (N.pt v) (N.pt w)
  have hcost := N.potential_trace 1 (fun _ => zero_lt_one) Q hQ h ha hb
  rw [(h.bounds N.piece_bounds).signed, ha, hb, hl] at hcost
  unfold Q at hcost
  linarith only [hcost]

/-- An unreachable pair would allow an arbitrarily large drop at
zero edge cost. -/
theorem preconnected (hg : Geodesic N.Piece) : G.Preconnected := by
  classical
  intro v w
  by_contra h
  let C := dist (N.pt v) (N.pt w) + 1
  let P := fun x => if G.Reachable v x then C else 0
  have hp : ∀ x y, G.Adj x y → P x ≤ N.len x y + P y := by
    intro x y e
    have he : G.Reachable v x ↔ G.Reachable v y :=
      ⟨fun a => a.trans e.reachable, fun a => a.trans e.symm.reachable⟩
    have heq : P x = P y := by simp only [P, he]
    rw [heq]
    exact le_add_of_nonneg_left (N.pos x y e).le
  have hh := N.vertex_bound hg P hp v w
  simp only [P, Reachable.rfl, ite_true, h, ite_false, add_zero, C] at hh
  linarith only [hh]

/-- On a finite vertex graph the least vertex cost is attained and
equals the ambient distance. The lower bound tests the function of
minimum graph cost to the destination. -/
theorem vertex_minimum [Fintype V] (hg : Geodesic N.Piece) (v w : V) :
    ∃ p : G.Walk v w, Signed.Minimizes N.len p ∧
      dist (N.pt v) (N.pt w) = Signed.cost N.len p := by
  have gc : G.Connected := { preconnected := N.preconnected hg, nonempty := ⟨v⟩ }
  choose p hp using fun x =>
    Signed.has_min gc N.len (fun r => (Signed.return_pos N.pos r).le) x w
  refine ⟨p v, hp v, le_antisymm ?_ ?_⟩
  · obtain ⟨q, hq, ha, hb, hl, _, _⟩ := N.realize 1 (p v)
    have h := (hq.bounds N.piece_bounds).endpoint
    rwa [ha, hb, hl] at h
  · let P := fun x => Signed.cost N.len (p x)
    have hP : ∀ x y, G.Adj x y → P x ≤ N.len x y + P y :=
      fun x y e => hp x (.cons e (p y))
    have h₀ : P w ≤ 0 := hp w .nil
    exact (N.vertex_bound hg P hP v w).trans (add_le_of_nonpos_right h₀)

#print axioms potential_trace
#print axioms unit_signed
#print axioms vertex_bound
#print axioms preconnected
#print axioms vertex_minimum

end GNRS.Trace.Network
