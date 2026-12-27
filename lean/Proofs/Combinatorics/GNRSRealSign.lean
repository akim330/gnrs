import Proofs.Combinatorics.GNRSEdgeWalks

/-!
# The opposite height on the same network

In §§6–8 of `Research/GNRSChangingLengths.md` the costs use both signs of
the tight height, with the already selected centers and the same metric.
The paths themselves stay fixed. We show that every admissible trace can
be read at the new rates, retaining endpoints, length and the entire
unsigned arclength functional.
-/

noncomputable section
namespace GNRS.Trace.Network
open SimpleGraph

variable {V X : Type*} [MetricSpace X] {G : SimpleGraph V} (N : Network X V G)

/-- Strict increase for the negated height means strict decrease for the
old height. Read both edges backwards to use the original disjointness. -/
lemma disjoint_down {v w u z : V} (e : G.Adj v w) (f : G.Adj u z)
    (d : N.h (N.pt w) < N.h (N.pt v)) (d' : N.h (N.pt z) < N.h (N.pt u))
    {t s : ℝ} (ht : t ∈ Set.Ioo 0 (N.len v w)) (hs : s ∈ Set.Ioo 0 (N.len u z))
    (he : N.path v w t = N.path u z s) : v = u ∧ w = z ∧ t = s := by
  rw [N.reverse v w e _ ⟨ht.1.le, ht.2.le⟩, N.reverse u z f _ ⟨hs.1.le, hs.2.le⟩] at he
  have ht' : N.len v w - t ∈ Set.Ioo 0 (N.len w v) :=
    ⟨sub_pos.mpr ht.2, (sub_lt_self _ ht.1).trans_eq (N.symm _ _ e)⟩
  have hs' : N.len u z - s ∈ Set.Ioo 0 (N.len z u) :=
    ⟨sub_pos.mpr hs.2, (sub_lt_self _ hs.1).trans_eq (N.symm _ _ f)⟩
  obtain ⟨rfl, rfl, h⟩ := N.disjoint w v z u e.symm f.symm d d' _ ht' _ hs' he
  exact ⟨rfl, rfl, sub_right_inj.mp h⟩

/-- Reverse the sign, preserving the underlying space and all charts. -/
def neg : Network X V G where
  pt := N.pt
  injective := N.injective
  h x := -N.h x
  len := N.len
  pos := N.pos
  tight v w e := by rw [neg_sub_neg, abs_sub_comm, N.tight v w e]
  path := N.path
  lip := N.lip
  start := N.start
  finish := N.finish
  reverse := N.reverse
  interior := N.interior
  disjoint := fun _ _ _ _ e f d d' _ ht _ hs =>
    N.disjoint_down e f (neg_lt_neg_iff.mp d) (neg_lt_neg_iff.mp d') ht hs
  slope v w e t ht := by
    have h := N.slope v w e t ht
    have hne : N.h (N.pt w) ≠ N.h (N.pt v) := by
      intro he
      have hp := N.pos v w e
      rw [N.tight v w e, he, sub_self, abs_zero] at hp
      exact lt_irrefl _ hp
    simp only [neg_lt_neg_iff]
    rw [neg_sub_neg, ← neg_sub, h]
    rcases hne.lt_or_gt with h' | h'
    · rw [ite_eq_left h', ite_eq_right h'.not_gt, neg_neg]
    · rw [ite_eq_right h'.not_gt, ite_eq_left h']

theorem neg_lipschitz (hl : LipschitzWith 1 N.h) : LipschitzWith 1 N.neg.h := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change dist (-N.h x) (-N.h y) ≤ _
  rw [Real.dist_eq, neg_sub_neg, abs_sub_comm, ← Real.dist_eq]
  exact hl.dist_le_mul x y

/-- Only the signed functional changes. The unsigned functional is unchanged
on all continuous inputs, so weighted lengths agree at every cutoff. -/
theorem neg_trace {p : Data X} (hp : Valid N.Piece p) :
    ∃ q : Data X, Valid N.neg.Piece q ∧ q.src = p.src ∧ q.dst = p.dst ∧
      q.len = p.len ∧ q.ds = p.ds := by
  induction hp with
  | stop x => exact ⟨Data.stop x, .stop x, rfl, rfl, rfl, rfl⟩
  | step hp =>
    obtain ⟨v, w, e, s, t, hs, hst, ht, rfl⟩ := hp
    exact ⟨arc (N.path v w) (N.lip v w e) (N.neg.rate v w) s t,
      .step ⟨v, w, e, s, t, hs, hst, ht, rfl⟩, rfl, rfl, rfl, rfl⟩
  | join _ _ he a b =>
    obtain ⟨p, hp, hs, ht, hl, hd⟩ := a
    obtain ⟨q, hq, hs', ht', hl', hd'⟩ := b
    exact ⟨p.join q, hp.join hq ((ht.trans he).trans hs'.symm), hs, ht',
      congrArg₂ (· + ·) hl hl', congrArg₂ (· + ·) hd hd'⟩

theorem neg_geodesic (hg : Geodesic N.Piece) : Geodesic N.neg.Piece := by
  intro x y
  obtain ⟨p, hp, ha, hb, hl⟩ := hg x y
  obtain ⟨q, hq, h₁, h₂, h₃, _⟩ := N.neg_trace hp
  exact ⟨q, hq, h₁.trans ha, h₂.trans hb, h₃.trans hl⟩

#print axioms disjoint_down
#print axioms neg
#print axioms neg_lipschitz
#print axioms neg_trace
#print axioms neg_geodesic

end GNRS.Trace.Network
