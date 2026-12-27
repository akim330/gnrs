import Proofs.Combinatorics.GNRSSteinerRounds

/-!
# The stage covers the inner annulus

Fix an unassigned vertex at distance below `q*d` from the terminals.
Walk to a nearest terminal and stop at the first old label. Each
maximal block of the unassigned prefix has a scattering replacement.
Even if it wanders outside the target annulus, every cluster touched
is eligible. Thus the arrival time increases by at most twice the
number of distinct names per block. The resulting bound contradicts
the clipped arrival time of any vertex still waiting after the stage.
-/

noncomputable section
open scoped Classical
namespace GNRS.Steiner
open SimpleGraph Problem

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {l : V → V → ℝ}
  {K U W : Set V} {r u : V → ℝ} {b d : ℝ} {t m : ℕ}
  {P : Parameters b t} {f g : V → K} {c : V → V} {x y : V}

/-- A cluster visited by a replacement walk is eligible. We charge
the walk to reach one member and the weak diameter to reach the rest. -/
theorem allowed_of_close (gc : G.Connected) (hl : Lengths G l) (hd : 0 < d)
    (hr : Nearest G l K r) (sc : Scatters G l U b t d c)
    (hx : x ∈ U) (h : r x ≤ P.q * d + b * d) :
    Allowed U r c (2 * (P.q * d)) (c x) := by
  intro z hz he
  have a := mul_le_mul_of_nonneg_right (show b + 1 ≤ P.q by
    linarith only [P.large, P.beta]) hd.le
  linarith only [hr.lip gc hl z x, sc.diam z hz x hx he, h, a]

/-- A single short block costs at most twice the scattering count
in the arrival-time potential. -/
theorem Round.block (gc : G.Connected) (hl : Lengths G l) (hd : 0 < d)
    (hr : Nearest G l K r) (sc : Scatters G l U b t d c)
    (H : Round G l r P d U f c m W g u) (p : G.Walk x y)
    (inside : Inside U p) (hx : r x ≤ P.q * d) (hp : Signed.cost l p ≤ d) :
    u x ≤ u y + 2 * t := by
  obtain ⟨s, I, hs, ls, cnt, cover⟩ := sc.route x y p inside hp
  let Z := {z | z ∈ U ∧ r z ≤ P.q * d + b * d}
  have hz : Inside Z s := by
    intro z h
    refine ⟨hs z h, ?_⟩
    have e := hl.dist_symm gc x z
    linarith only [hr.lip gc hl z x, e, dist_support gc hl s h, ls, hx]
  have small : b * d ≤ P.q * d :=
    mul_le_mul_of_nonneg_right (by linarith only [P.large, P.beta]) hd.le
  have h := charge_clusters (Z := Z) (A := Set.univ) (u := u)
    (B := 0) (E := 1) (R := b * d) hl le_rfl zero_le_one
    (fun x hx y _ e le => H.rise x hx.1 (allowed_of_close gc hl hd hr sc hx.1 hx.2)
      y e (le.trans small))
    (fun _ _ p _ _ h => False.elim (h _ p.start_mem_support (Set.mem_univ _))) c
    (fun x hx _ y hy _ e => (H.constant x hx.1 y hy.1 e).2.2)
    s hz ls I (fun z h _ => cover z h)
  linarith only [h, show (I.card : ℝ) ≤ t by exact_mod_cast cnt]

/-- Sum the block costs along the prefix of a terminal route.
Retaining the total-cost hypothesis bounds each joining edge too. -/
theorem Round.travel (gc : G.Connected) (hl : Lengths G l) (hd : 0 < d)
    (hr : Nearest G l K r) (sc : Scatters G l U b t d c)
    (H : Round G l r P d U f c m W g u) (p : G.Walk x y)
    (inside : Inside {z | z ∈ U ∧ r z ≤ P.q * d} p) (hp : Signed.cost l p ≤ P.q * d) :
    d * u x ≤ d * u y + (2 * t + 1) * Signed.cost l p + 2 * t * d := by
  suffices ∀ n, p.length ≤ n →
      d * u x ≤ d * u y + (2 * t + 1) * Signed.cost l p + 2 * t * d from
    this _ le_rfl
  intro n
  induction n using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    intro hn
    have pos : 0 ≤ 2 * (t : ℝ) + 1 := by positivity
    have hx := (inside x p.start_mem_support).2
    by_cases h : Signed.cost l p ≤ d
    · have bnd := H.block gc hl hd hr sc p (fun z h => (inside z h).1) hx h
      linarith only [mul_le_mul_of_nonneg_left bnd hd.le, mul_nonneg pos (hl.cost_nonneg p)]
    obtain ⟨v, w, q, e, s, rfl, hq, he⟩ := split_budget G l hd.le p (lt_of_not_ge h)
    rw [Signed.cost_append, Signed.cost_cons] at hp ⊢
    rw [Walk.length_append, Walk.length_cons] at hn
    have qin : Inside {z | z ∈ U ∧ r z ≤ P.q * d} q :=
      fun z h => inside z (Walk.support_subset_support_append_left _ _ h)
    have sin : Inside {z | z ∈ U ∧ r z ≤ P.q * d} s := fun z h =>
      inside z (Walk.support_subset_support_append_right _ _ (s.support_subset_support_cons e h))
    have bnd := H.block gc hl hd hr sc q (fun z h => (qin z h).1) hx hq
    have vq := qin _ q.end_mem_support
    have lr := hl.cost_nonneg s
    have lq := hl.cost_nonneg q
    have le := hl.pos _ _ e
    have hb : 0 ≤ b * d := mul_nonneg (by linarith only [P.beta]) hd.le
    have hv := H.rise v vq.1 (allowed_of_close gc hl hd hr sc vq.1
      (vq.2.trans (le_add_of_nonneg_right hb))) w e (by linarith)
    have hrec := ih s.length (by omega) s sin (by linarith) le_rfl
    linarith only [mul_le_mul_of_nonneg_left bnd hd.le, mul_le_mul_of_nonneg_left hv hd.le,
      hrec, mul_le_mul_of_nonneg_left he.le pos]

/-- Every vertex closer than the next scale has been assigned. -/
theorem Round.coverage (gc : G.Connected) (hl : Lengths G l) (hd : 0 < d)
    (hr : Nearest G l K r) (sc : Scatters G l U b t d c)
    (start : Ready G l K r P d U f) (H : Round G l r P d U f c P.n W g u)
    (hx : x ∈ W) : P.q * d ≤ r x := by
  by_contra! h
  obtain ⟨a, ha⟩ := hr.hit x
  obtain ⟨p, hp⟩ := hl.shortest gc x a
  have lp := (distance_eq hp).symm.trans ha
  have near (z) (hz : z ∈ p.support) : r z ≤ P.q * d := by
    have hz' : z ∈ p.reverse.support := by simpa using hz
    have hs := dist_support gc hl p.reverse hz'
    rw [hl.cost_reverse, hl.dist_symm gc, lp] at hs
    exact (hr.le z a).trans (hs.trans h.le)
  rcases first_exit U p (H.sub hx) with all | ⟨v, w, q, e, s, rfl, hq, hw⟩
  · exact (start.fixed a).1 (all _ p.end_mem_support)
  rw [Signed.cost_append, Signed.cost_cons] at lp
  have vnear := near _ (Walk.support_subset_support_append_left _ _ q.end_mem_support)
  have inside : Inside {z | z ∈ U ∧ r z ≤ P.q * d} q := fun z hz =>
    ⟨hq _ hz, near z (Walk.support_subset_support_append_left _ _ hz)⟩
  have ls := hl.cost_nonneg s
  have lq := hl.cost_nonneg q
  have le := hl.pos _ _ e
  have bound : Signed.cost l q ≤ P.q * d := by linarith
  have travel := H.travel gc hl hd hr sc q inside bound
  have hb : 0 ≤ b * d := mul_nonneg (by linarith only [P.beta]) hd.le
  have last := H.rise v (hq _ q.end_mem_support) (allowed_of_close gc hl hd hr sc
    (hq _ q.end_mem_support) (vnear.trans (le_add_of_nonneg_right hb))) w e (by linarith)
  rw [(H.old w hw).2] at last
  rw [H.clipped x hx] at travel
  have pos : 0 ≤ 2 * (t : ℝ) + 1 := by positivity
  linarith only [hd, travel, mul_le_mul_of_nonneg_left last hd.le,
    mul_le_mul_of_nonneg_left bound pos, mul_le_mul_of_nonneg_right P.rounds hd.le]

omit [Fintype V] in
/-- The displacement gained during this stage is at most half the
current budget. The previous budget fits in the remaining half. -/
theorem Round.scale (hd : 0 < d) (H : Round G l r P d U f c P.n W g u)
    (hx : x ∉ W) : distance G l x (g x) ≤ P.L * d := by
  have half : P.L * d / P.q ≤ P.L * d / 2 :=
    div_le_div_of_nonneg_left (mul_nonneg P.L_nonneg hd.le) (by norm_num)
      (by linarith only [P.q_big])
  have step : P.n * ((P.q + 1) * d) = P.L * d / 2 := by unfold Parameters.L; ring
  linarith only [H.moved x hx, half, step]

/-- The full round count preserves the starting invariants at the
next scale. Previously assigned labels retain their old radius bound. -/
theorem Round.advance (gc : G.Connected) (hl : Lengths G l) (hd : 0 < d)
    (hr : Nearest G l K r) (sc : Scatters G l U b t d c)
    (start : Ready G l K r P d U f) (H : Round G l r P d U f c P.n W g u) :
    Ready G l K r P (P.q * d) W g := by
  refine ⟨H.toLabeled, fun x hx => H.coverage gc hl hd hr sc start hx, ?_, ?_⟩
  · intro x hx
    rw [show P.L * (P.q * d) / P.q = P.L * d by
      rw [div_eq_iff P.q_pos.ne']; ring]
    exact H.scale hd hx
  · intro x hx
    by_cases h : x ∈ U
    · exact (H.scale hd hx).trans (mul_le_mul_of_nonneg_left (start.far x h) P.L_nonneg)
    · rw [(H.old x h).1]
      exact start.radius x h

#print axioms allowed_of_close
#print axioms Round.block
#print axioms Round.travel
#print axioms Round.coverage
#print axioms Round.scale
#print axioms Round.advance

end GNRS.Steiner
