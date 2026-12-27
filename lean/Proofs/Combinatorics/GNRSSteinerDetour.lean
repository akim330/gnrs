import Proofs.Combinatorics.GNRSSteinerCoverage
import Proofs.Combinatorics.GNRSSteinerQuotient

/-!
# Detours through one or two consecutive stages

For a walk in the unassigned graph, use the scattering replacement at
the present scale. Charge the marked clusters once each using the
distance to the last label as a potential. The gaps are still unassigned.
They fit the next scale and start within four times that scale of the
terminals. This allows a second scattering replacement whose vertices
all receive their labels at that next stage.
-/

noncomputable section
open scoped Classical
namespace GNRS.Steiner
open SimpleGraph Problem

variable {V : Type*} {G : SimpleGraph V} {l : V → V → ℝ}
  {K U W : Set V} {r u : V → ℝ} {b d : ℝ} {t : ℕ}
  {P : Parameters b t} {f g φ : V → K} {c : V → V} {x y : V}

/-- The estimate needed for gaps at one scale. -/
def Single (G : SimpleGraph V) (l : V → V → ℝ) (r : V → ℝ)
    (P : Parameters b t) (d : ℝ) (U : Set V) (φ : V → K) : Prop :=
  ∀ x y (p : G.Walk x y), Inside U p → Signed.cost l p ≤ d → r x ≤ 4 * d →
    D G l φ x y ≤ P.F * d

/-- Short blocks use a radius-relative budget, independent of the
scale of the first assigned vertex on the block. -/
def Short (G : SimpleGraph V) (l : V → V → ℝ) (r : V → ℝ)
    (P : Parameters b t) (U : Set V) (φ : V → K) : Prop :=
  ∀ x y (p : G.Walk x y), Inside U p → Signed.cost l p ≤ r x / (8 * P.q) →
    D G l φ x y ≤ P.C * r x

variable [Fintype V]

/-- A detour charges only marked clusters and unmarked gaps. Neither
the number of edges nor the number of visits to a fixed cluster appears. -/
theorem Round.detour (gc : G.Connected) (hl : Lengths G l) (hd : 0 < d)
    (hr : Nearest G l K r) (sc : Scatters G l U b t d c)
    (H : Round G l r P d U f c P.n W g u) (F : Final G l r P φ)
    (agree : ∀ x ∉ W, φ x = g x) (p : G.Walk x y)
    (inside : Inside U p) (hp : Signed.cost l p ≤ d) (hx : r x ≤ 3 * P.q * d)
    {B : ℝ} (hb : 0 ≤ B)
    (gap : ∀ v w (s : G.Walk v w), Inside W s → Signed.cost l s ≤ b * d →
      r v ≤ r x + b * d → D G l φ v w ≤ B) :
    D G l φ x y ≤ B + t * (B + 2 * (P.E * d)) := by
  obtain ⟨s, I, hs, ls, cnt, cover⟩ := sc.route x y p inside hp
  let Z := {z | z ∈ U ∧ r z ≤ r x + b * d}
  have hz : Inside Z s := by
    intro z h
    refine ⟨hs z h, ?_⟩
    linarith only [hr.lip gc hl z x, hl.dist_symm gc x z, dist_support gc hl s h, ls]
  have small : b * d ≤ P.q * d :=
    mul_le_mul_of_nonneg_right (by linarith only [P.large, P.beta]) hd.le
  have edges (v) (hv : v ∈ Z) (w) (hw : w ∈ Z) (e : G.Adj v w) (le : l v w ≤ b * d) :
      D G l φ v y ≤ D G l φ w y + P.E * d := by
    have a : r v ≤ 4 * P.q * d := by linarith only [hv.2, hx, small]
    have a' : r w ≤ 4 * P.q * d := by linarith only [hw.2, hx, small]
    unfold Parameters.E
    linarith only [F.tri gc hl v w y, F.edge gc hl e, le, small,
      mul_le_mul_of_nonneg_left a P.L_nonneg, mul_le_mul_of_nonneg_left a' P.L_nonneg]
  have gaps (v w) (q : G.Walk v w) (h : Inside Z q) (lq : Signed.cost l q ≤ b * d)
      (hw : Inside Wᶜᶜ q) : D G l φ v y ≤ D G l φ w y + B := by
    rw [compl_compl] at hw
    linarith only [F.tri gc hl v w y, gap v w q hw lq (h _ q.start_mem_support).2]
  have same (v) (hv : v ∈ Z) (av : v ∈ Wᶜ) (w) (hw : w ∈ Z) (aw : w ∈ Wᶜ)
      (e : c v = c w) : D G l φ v y = D G l φ w y := by
    unfold D
    rw [agree v av, agree w aw, (H.constant _ hv.1 _ hw.1 e).2.1 av]
  have e0 := mul_nonneg P.E_nonneg hd.le
  have h := charge_clusters (u := fun v => D G l φ v y) hl hb e0 edges gaps c same
    s hz ls I (fun z h _ => cover z h)
  rw [F.diag gc hl, zero_add] at h
  exact h.trans (add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast cnt)
    (by positivity)) _)

/-- Close to the terminals at the current scale, no gap can remain.
The radius bound on a replacement point would contradict coverage. -/
theorem Round.single (gc : G.Connected) (hl : Lengths G l) (hd : 0 < d)
    (hr : Nearest G l K r) (sc : Scatters G l U b t d c)
    (H : Round G l r P d U f c P.n W g u) (F : Final G l r P φ)
    (agree : ∀ x ∉ W, φ x = g x) (far : ∀ x ∈ W, P.q * d ≤ r x) :
    Single G l r P d U φ := by
  intro x y p inside hp hx
  have large := mul_le_mul_of_nonneg_right P.q_big hd.le
  have size := mul_lt_mul_of_pos_right (show 4 + b < P.q by
    linarith only [P.large, P.beta]) hd
  have h := H.detour gc hl hd hr sc F agree p inside hp
    (by linarith only [large, hx, hd]) (B := 0) le_rfl (by
      intro v w q hq _ hv
      linarith only [far _ (hq _ q.start_mem_support), size, hx, hv])
  unfold Parameters.F
  linarith only [h]

/-- In the larger range, each gap can use the single-stage estimate
at scale `q*d`. -/
theorem Round.two (gc : G.Connected) (hl : Lengths G l) (hd : 0 < d)
    (hr : Nearest G l K r) (sc : Scatters G l U b t d c)
    (H : Round G l r P d U f c P.n W g u) (F : Final G l r P φ)
    (agree : ∀ x ∉ W, φ x = g x) (next : Single G l r P (P.q * d) W φ)
    (p : G.Walk x y) (inside : Inside U p) (hp : Signed.cost l p ≤ d)
    (hx : r x ≤ 3 * P.q * d) : D G l φ x y ≤ P.C * d := by
  have small : b * d ≤ P.q * d :=
    mul_le_mul_of_nonneg_right (by linarith only [P.large, P.beta]) hd.le
  have h := H.detour gc hl hd hr sc F agree p inside hp hx
    (mul_nonneg P.F_nonneg (mul_nonneg P.q_pos.le hd.le)) (by
      intro v w q hq lq hv
      exact next v w q hq (lq.trans small) (by linarith only [hx, hv, small]))
  unfold Parameters.C
  linarith only [h]

/-- At the first stage touching the block, the radius-relative budget
fits into one scale. If the block remains untouched, pass it to the
next stage without spending anything. -/
theorem Round.short (gc : G.Connected) (hl : Lengths G l) (hd : 0 < d)
    (hr : Nearest G l K r) (sc : Scatters G l U b t d c)
    (start : Ready G l K r P d U f) (H : Round G l r P d U f c P.n W g u)
    (F : Final G l r P φ) (agree : ∀ x ∉ W, φ x = g x)
    (one : Single G l r P (P.q * d) W φ) (next : Short G l r P W φ) :
    Short G l r P U φ := by
  intro x y p inside hp
  by_cases untouched : Inside W p
  · exact next x y p untouched hp
  unfold Inside at untouched
  push Not at untouched
  obtain ⟨v, hv, hw⟩ := untouched
  have hv' := H.near v (inside _ hv) hw
  have hx := start.far x (inside _ p.start_mem_support)
  have hq := P.q_pos
  have len := (le_div_iff₀ (by positivity : 0 < 8 * P.q)).mp hp
  have frac : 4 * Signed.cost l p ≤ r x := by
    linarith only [len, mul_le_mul_of_nonneg_right P.q_big (hl.cost_nonneg p),
      hl.cost_nonneg p]
  have bound : r x ≤ 3 * P.q * d := by
    linarith only [frac, hv', hr.lip gc hl x v, dist_support gc hl p hv, hx, hd]
  have cost : Signed.cost l p ≤ d := by
    apply le_of_mul_le_mul_left _ hq
    linarith only [bound, len, mul_pos hq hd]
  exact (H.two gc hl hd hr sc F agree one p inside cost bound).trans
    (mul_le_mul_of_nonneg_left hx P.C_nonneg)

#print axioms Round.detour
#print axioms Round.single
#print axioms Round.two
#print axioms Round.short

end GNRS.Steiner
