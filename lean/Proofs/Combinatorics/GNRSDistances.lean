import Proofs.Combinatorics.GNRSAvailable

/-!
# Distance estimates at available demand endpoints on the actual graph

Equations (16) and (17) of §7 of `Research/GNRSChangingLengths.md`.
All original, shortened and directed distances use real edge costs
minimized over graph walks. First give the estimates on each minimizing
walk. Then pass to the original distance between the endpoints.
-/

noncomputable section
namespace GNRS.Changing.Picked
open SimpleGraph Trace RecordBlocks

variable {X Λ Ω Ψ ι V : Type*} [MetricSpace X] {G : SimpleGraph V}
  [DecidableEq ι] [Fintype ι] {D : Setup X Λ Ω Ψ ι} (A : Picked D)
  (N : Network X V G) {v w : V} {j : ℕ} {d : ℝ}

/-- Integrated lengths used at level `j`. -/
abbrev length (j : ℕ) := N.length (A.density j)

lemma positive_density (j : ℕ) (x : X) : 0 < (A.scales j).weight x :=
  mul_pos (Real.exp_pos _) (Real.exp_pos _)

lemma lengths (j : ℕ) : Problem.Lengths G (A.length N j) :=
  Shifts.density_lengths _ _ _ _ _ _

lemma short (j : ℕ) (e : G.Adj v w) : A.length N j v w ≤ N.len v w :=
  N.shortened_le _ (Network.profile_nonneg A.centers D.b _) A.cap A.rate.le v w e

omit [DecidableEq ι] [Fintype ι] in
lemma original : Problem.Lengths G N.len :=
  ⟨N.pos, N.symm⟩

variable [Fintype V] (gc : G.Connected) (hg : Geodesic N.Piece)
include gc hg

/-- Equation (16) applies to either kind of minimizing walk. The
discounted arclength on a directed minimizer is still unsigned here. -/
theorem lost_length (dir : Bool) {p : G.Walk v w}
    (hp : Signed.Minimizes (N.price dir (A.length N j)) p) :
    Signed.cost N.len p - Signed.cost (A.length N j) p ≤
      A.τ * (Signed.cost N.len p + scale j) := by
  unfold length at hp ⊢
  rw [← A.weight_eq j] at hp ⊢
  obtain ⟨q, hq, _, _, hl, hd, _⟩ := N.measured_min dir gc hg (A.scales j) hp
  have h := (N.measured hg dir).total_loss (A.scales j)
    (by linarith only [D.H_ge] : 0 < D.H) A.absorb A.small
    (A.record N hg dir j) hq (scale_pos j).le (A.radii_bound j)
  have hw : (A.scales j).weight = (A.scales j).density (A.scales j).radii := by
    ext x
    change Real.exp 0 * (A.scales j).density (A.scales j).radii x = _
    rw [Real.exp_zero, one_mul]
  rw [Walks.loss, map_sub, Walks.ds_one, ← hw] at h
  rw [← hl, ← hd]
  exact h

/-- Endpoint form of (16), with no availability restriction. -/
theorem estimate (j : ℕ) (v w : V) :
    Problem.distance G N.len v w ≤
      (Problem.distance G (A.length N j) v w + A.τ * scale j) / (1 - A.τ) := by
  obtain ⟨p, hp⟩ := (A.lengths N j).shortest gc v w
  have hl := A.lost_length N gc hg (j := j) false hp
  rw [Problem.distance_eq hp]
  apply ((original N).dist_le gc p).trans
  apply (le_div_iff₀ (by linarith only [A.tol])).mpr
  linarith only [hl]

/-- Symmetric estimate on the original length of a shortened minimizer. -/
theorem marked_walk (hd : 0 < d) (av : A.Available (N.pt v) d j)
    {p : G.Walk v w} (hp : Signed.Minimizes (A.length N j) p) :
    Signed.cost N.len p ≤ 2 * Problem.distance G (A.length N j) v w +
      2 * A.τ * Signed.cost N.len p + A.τ * d := by
  rw [Problem.distance_eq hp]
  unfold length at hp ⊢
  rw [← A.weight_eq j] at hp ⊢
  obtain ⟨q, hq, hs, _, hl, hw, _⟩ := N.measured_min false gc hg (A.scales j) hp
  have hm := A.mark hd av
  rw [← hs] at hm
  rw [← hl, ← hw]
  exact (N.measured hg false).marked_length (A.scales j)
    (by linarith only [D.H_ge]) A.absorb A.small (A.record N hg false j) hq hm rfl rfl

/-- Directed estimate, where the height change is not discounted on the left. -/
theorem marked_dir_walk (hd : 0 < d) (av : A.Available (N.pt v) d j)
    {p : G.Walk v w} (hp : Signed.Minimizes (Network.directed N.height (A.length N j)) p) :
    Signed.cost N.len p - N.height w + N.height v ≤
      2 * Problem.distance G (Network.directed N.height (A.length N j)) v w +
        4 * A.τ * Signed.cost N.len p + 2 * A.τ * d := by
  unfold length at hp ⊢
  rw [← A.weight_eq j] at hp ⊢
  obtain ⟨q, hq, hs, ht, hl, _, hw⟩ := N.measured_min true gc hg (A.scales j) hp
  have hm := A.mark hd av
  rw [← hs] at hm
  have h := (N.measured hg true).marked_directed (A.scales j)
    (by linarith only [D.H_ge]) A.absorb A.small (A.record N hg true j) hq hm rfl
    (N.payment_bound true q.property)
  change q.val.len - N.h q.val.dst + N.h q.val.src ≤
    2 * q.val.payment true (A.scales j).weight + 4 * A.τ * q.val.len + 2 * A.τ * d at h
  rw [hl, ht, hs, hw] at h
  exact h

/-- At a mark the additive term uses the demand length, even if the
level causing the discount is arbitrarily larger. -/
theorem marked (hd : 0 < d) (av : A.Available (N.pt v) d j) (w : V) :
    Problem.distance G N.len v w ≤ 2 * Problem.distance G (A.length N j) v w +
      2 * A.τ * Problem.distance G N.len v w + A.τ * d := by
  obtain ⟨p, hp⟩ := (A.lengths N j).shortest gc v w
  have hu := sub_nonneg.mpr ((original N).dist_le gc p)
  have ht : 0 ≤ 1 - 2 * A.τ := by linarith only [A.tol]
  linarith only [mul_nonneg ht hu, A.marked_walk N gc hg hd av hp]

theorem marked_dir (hd : 0 < d) (av : A.Available (N.pt v) d j) (w : V) :
    Problem.distance G N.len v w - N.height w + N.height v ≤
      2 * Problem.distance G (Network.directed N.height (A.length N j)) v w +
        4 * A.τ * Problem.distance G N.len v w + 2 * A.τ * d := by
  obtain ⟨p, hp⟩ := Network.directed_shortest gc (A.lengths N j) N.height v w
  have hu := sub_nonneg.mpr ((original N).dist_le gc p)
  have ht : 0 ≤ 1 - 4 * A.τ := by linarith only [A.tol]
  linarith only [mul_nonneg ht hu, A.marked_dir_walk N gc hg hd av hp]

/-- Equation (15) with the very same shortened lengths. -/
theorem potential (j : ℕ) :
    ∃ P : V → ℝ, ∀ v w, G.Adj v w → N.height v < N.height w →
      P v < P w ∧ A.length N j v w / 1000 ≤ P w - P v ∧
        P w - P v ≤ 2001 * A.length N j v w / 1000 :=
  N.potential D gc hg A.sized A.selected (consecutive D j) A.absorb
    A.positive.le A.tol A.slow A.small A.rate.le

#print axioms positive_density
#print axioms lengths
#print axioms short
#print axioms original
#print axioms lost_length
#print axioms estimate
#print axioms marked_walk
#print axioms marked_dir_walk
#print axioms marked
#print axioms marked_dir
#print axioms potential

end GNRS.Changing.Picked
