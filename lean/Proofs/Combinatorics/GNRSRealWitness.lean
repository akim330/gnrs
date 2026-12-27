import Proofs.Combinatorics.GNRSRealTimed
import Proofs.Combinatorics.GNRSWitnessTransfer

/-!
# The suffix condition on an actual simple graph path

Transfer the time inequality (3) of `Research/GNRSChangingLengths.md` to
all positions of a finite simple path. The vertex version applies to
every decomposition into a prefix and a suffix. The edge version charges
both the rest of that edge and the subsequent walk. We prove it for the
actual probe, then also for the affine interpolation of its vertex values.

The geometric exterior containing an initial vertex gives reachability
in the induced subgraph of vertices outside any smaller shifted ball
contained in the original one. In particular this applies to §8.
-/

noncomputable section
namespace GNRS.Trace.Network
open SimpleGraph Set WitnessTransfer

variable {X V : Type*} [MetricSpace X] {G : SimpleGraph V} (N : Network X V G)
  {v w : V} {P : ℝ → X} {s t : ℝ} {u : X → ℝ} {a budget : ℝ}

/-- At a vertex, use the cost of the whole remaining graph walk. In an
edge, add just the remaining distance `len x y - z` to the cost after it. -/
structure SuffixBound (p : G.Walk v w) (u : X → ℝ) (a budget : ℝ) : Prop where
  vertex : ∀ {x : V} (q : G.Walk v x) (r : G.Walk x w), p = q.append r →
    a * Signed.cost N.len r + u (N.pt x) - u (N.pt w) ≤ budget
  edge : ∀ {x y : V} (q : G.Walk v x) (e : G.Adj x y) (r : G.Walk y w),
    p = q.append (.cons e r) → ∀ z ∈ Icc 0 (N.len x y),
      a * (N.len x y - z + Signed.cost N.len r) + u (N.path x y z) - u (N.pt w) ≤ budget

/-- Each position is paid for by a single old visit to that same point.
No regularity or linearity assumption on the probe is needed here. -/
theorem Timed.suffix_bound {N : Network X V G} {p : G.Walk v w}
    (h : N.Timed P s t p) (hst : s ≤ t) (ha : 0 ≤ a)
    (hdef : ∀ r ∈ Icc s t, a * (t - r) + u (P r) - u (N.pt w) ≤ budget) :
    N.SuffixBound p u a budget := by
  constructor
  · intro x q r he
    rw [he] at h
    obtain ⟨b, hb, heq, hl⟩ := (h.suffix q).start hst
    have hd := hdef b hb
    rw [heq] at hd
    linarith only [hd, mul_le_mul_of_nonneg_left hl ha]
  · intro x y q e r he z hz
    rw [he] at h
    have h' := h.suffix q
    rw [Timed] at h'
    obtain ⟨b, hb, heq, hl⟩ := h'.1 z hz
    have hd := hdef b hb
    rw [heq] at hd
    linarith only [hd, mul_le_mul_of_nonneg_left hl ha]

/-- Evaluate the bound on the suffix beginning with the first visit to
a specified vertex. On a simple path that visit is unique. -/
lemma SuffixBound.drop {N : Network X V G} [DecidableEq V] {p : G.Walk v w}
    (h : N.SuffixBound p u a budget) (x : V) (hx : x ∈ p.support) :
    a * Signed.cost N.len (p.dropUntil x hx) + u (N.pt x) - u (N.pt w) ≤ budget :=
  h.vertex _ _ (p.take_spec hx).symm

/-- For affine interpolation, the two vertex inequalities combine with
the same coefficients as the remaining fraction of the edge. -/
lemma SuffixBound.affine {N : Network X V G} {p : G.Walk v w}
    (h : N.SuffixBound p u a budget) {x y : V} (q : G.Walk v x)
    (e : G.Adj x y) (r : G.Walk y w) (he : p = q.append (.cons e r))
    {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    a * ((1 - θ) * N.len x y + Signed.cost N.len r) +
      ((1 - θ) * u (N.pt x) + θ * u (N.pt y)) - u (N.pt w) ≤ budget := by
  have hx := h.vertex _ _ he
  have hy := h.vertex (q.concat e) r (by
    rw [Walk.concat_eq_append, ← Walk.append_assoc, Walk.cons_nil_append, he])
  rw [Signed.cost_cons] at hx
  linarith only [mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hθ.2),
    mul_le_mul_of_nonneg_left hy hθ.1]

variable [Finite V]

/-- Extract a simple path satisfying the full suffix test once the
initial and terminal visits are vertices of this subdivision. -/
theorem read_test (hg : Geodesic N.Piece) (hN : LipschitzWith 1 N.h)
    (ha : 0 ≤ a) (hst : s ≤ t) (hp : LipschitzOnWith 1 P (Icc s t))
    (hs : P s = N.pt v) (ht : P t = N.pt w)
    (hdef : ∀ r ∈ Icc s t, a * (t - r) + u (P r) - u (N.pt w) ≤ budget) :
    ∃ p : G.Walk v w, p.IsPath ∧ N.SuffixBound p u a budget := by
  obtain ⟨p, hpath, h⟩ := N.timed_path hg hN hst hp hs ht
  exact ⟨p, hpath, h.suffix_bound hst ha hdef⟩

/-- Discrete connectivity outside a ball. Include membership of both
vertices so the definition also covers a root inside the forbidden ball. -/
def Outside (o v : V) (z : X) (r : ℝ) : Prop :=
  ∃ (ho : r ≤ dist (N.pt o) z) (hv : r ≤ dist (N.pt v) z),
    (G.induce {w | r ≤ dist (N.pt w) z}).Reachable ⟨o, ho⟩ ⟨v, hv⟩

/-- Moving the center from `x` to `z` costs at most their distance in
radius. Every vertex in the old exterior component remains admissible. -/
theorem exterior_outside (hg : Geodesic N.Piece) {o : V} {x z : X} {R r : ℝ}
    (hy : N.pt v ∈ exterior (N.pt o) x R) (hshift : r + dist z x ≤ R) :
    N.Outside o v z r := by
  have ho : N.pt o ∈ exterior (N.pt o) x R :=
    mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp ⟨_, hy⟩)
  have sub : ∀ w, N.pt w ∈ exterior (N.pt o) x R → r ≤ dist (N.pt w) z := by
    intro w hw
    have h : R ≤ dist (N.pt w) x := connectedComponentIn_subset _ _ hw
    linarith only [h, hshift, dist_triangle (N.pt w) z x]
  exact ⟨sub o ho, sub v hy,
    N.induced_reachable hg (C := exterior (N.pt o) x R) (U := {w | r ≤ dist (N.pt w) z})
      isPreconnected_connectedComponentIn sub _ _ ho hy⟩

#print axioms Timed.suffix_bound
#print axioms SuffixBound.drop
#print axioms SuffixBound.affine
#print axioms read_test
#print axioms exterior_outside

end GNRS.Trace.Network
