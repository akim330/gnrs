import Proofs.Combinatorics.GNRSSteinerAssignment

/-!
# Deterministic terminal contractions from connected scattering

This is the metric and connected-fiber statement used for the base
components in §11 of `Papers/gnrs-article.tex`. The uniform theorem
`terminal_contractions` assumes the scattering input on all unassigned
induced graphs. It does not assume the existence of the contraction.

The proof follows the annuli and detours of
`Research/GNRSTerminalContractions.md`. The estimates are intentionally
loose. In particular the potential argument charges a cluster twice,
which changes only the uniform constant.
-/

noncomputable section
open scoped Classical
namespace GNRS.Steiner
open SimpleGraph Problem

universe u

variable {V : Type u} {G : SimpleGraph V} {l : V → V → ℝ}
  {K : Set V} {r : V → ℝ} {b : ℝ} {t : ℕ}
  {P : Parameters b t} {f : V → K} {x y : V}

/-- The terminal names are fixed, each fiber induces a connected
subgraph, and the graph with exactly the surviving edges has the
claimed stretch for the original terminal distances as edge lengths. -/
structure Contracts (G : SimpleGraph V) (l : V → V → ℝ) (K : Set V)
    (B : ℝ) (f : V → K) : Prop where
  fixes : ∀ a : K, f a = a
  fibers : ∀ a : K, (G.induce {z | f z = a}).Connected
  minor : Minor (quotient G f) G
  connected : (quotient G f).Connected
  lengths : Lengths (quotient G f) (weight G l K)
  bounds : ∀ a b : K, distance G l a b ≤ distance (quotient G f) (weight G l K) a b ∧
    distance (quotient G f) (weight G l K) a b ≤ B * distance G l a b

variable [Fintype V]

/-- A short block meeting a terminal must have zero length. This
includes the last block of any route ending at a terminal. -/
theorem Nearest.zero_block (gc : G.Connected) (hl : Lengths G l)
    (hr : Nearest G l K r) (P : Parameters b t) (p : G.Walk x y)
    (hp : Signed.cost l p ≤ r x / (8 * P.q))
    {z : V} (hz : z ∈ p.support) (hk : z ∈ K) : Signed.cost l p = 0 := by
  have lower := (hr.le x ⟨z, hk⟩).trans (dist_support gc hl p hz)
  have hq := P.q_pos
  have len := (le_div_iff₀ (by positivity : 0 < 8 * P.q)).mp hp
  linarith only [lower, len, hl.cost_nonneg p,
    mul_le_mul_of_nonneg_right P.q_big (hl.cost_nonneg p)]

/-- Extend the short-block estimate to all walks, including a
singleton block at a terminal. -/
theorem Final.block (gc : G.Connected) (hl : Lengths G l)
    (hr : Nearest G l K r) (F : Final G l r P f) (short : Short G l r P Kᶜ f)
    (p : G.Walk x y) (hp : Signed.cost l p ≤ r x / (8 * P.q)) :
    D G l f x y ≤ P.C * r x := by
  by_cases h : Inside Kᶜ p
  · exact short _ _ p h hp
  unfold Inside at h
  push Not at h
  obtain ⟨z, hz, hk⟩ := h
  have e := hl.cost_zero p (hr.zero_block gc hl P p hp hz (by simpa using hk))
  rw [← e, F.diag gc hl]
  exact mul_nonneg P.C_nonneg (hr.nonneg gc hl x)

/-- A short block and its outgoing edge pay for the change of
distance to the destination label. -/
theorem Final.leaving (gc : G.Connected) (hl : Lengths G l)
    (hr : Nearest G l K r) (F : Final G l r P f) (short : Short G l r P Kᶜ f)
    (y : V) {v w : V} (p : G.Walk x v) (e : G.Adj v w)
    (hp : Signed.cost l p ≤ r x / (8 * P.q)) (he : r x / (8 * P.q) < Signed.cost l p + l v w) :
    D G l f x y ≤ D G l f w y + P.stretch * (Signed.cost l p + l v w) := by
  have hq := P.q_pos
  have len := (le_div_iff₀ (by positivity : 0 < 8 * P.q)).mp hp
  have len' := (div_lt_iff₀ (by positivity : 0 < 8 * P.q)).mp he
  have rv : r v ≤ 2 * r x := by
    linarith only [hr.lip gc hl v x, hl.dist_symm gc v x, hl.dist_le gc p, len,
      hl.cost_nonneg p, mul_le_mul_of_nonneg_right P.q_big (hl.cost_nonneg p)]
  have rw' : r w ≤ 2 * r x + l v w := by
    linarith only [hr.lip gc hl w v, hl.dist_symm gc w v, hl.dist_le_edge gc e, rv]
  have a := P.C_nonneg
  have b := P.L_nonneg
  have c : 0 ≤ P.C + 4 * P.L := by positivity
  unfold Parameters.stretch
  linarith only [F.tri gc hl x v y, F.tri gc hl v w y, F.block gc hl hr short p hp,
    F.edge gc hl e, mul_le_mul_of_nonneg_left rv b, mul_le_mul_of_nonneg_left rw' b,
    mul_le_mul_of_nonneg_left len'.le c, hl.cost_nonneg p, mul_nonneg b (hl.cost_nonneg p)]

/-- Sum maximal blocks and then take a shortest original route between
terminals. No comparison of distances to a different graph is needed
for the weights on the quotient. -/
theorem Final.contracts (gc : G.Connected) (hl : Lengths G l)
    (hr : Nearest G l K r) (F : Final G l r P f) (short : Short G l r P Kᶜ f) :
    Contracts G l K P.stretch f := by
  refine ⟨fun a => (F.fixed a).2, F.fiber, F.minor, F.connected gc, quotient_lengths gc hl f,
    fun a z => ⟨F.lower gc hl a z, ?_⟩⟩
  obtain ⟨p, hp⟩ := hl.shortest gc a z
  have hq := P.q_pos
  have H := charge_blocks (Z := Set.univ) (u := fun x => D G l f x z)
    (E := P.stretch) (B := 0) l (fun x => r x / (8 * P.q))
    (fun x _ => div_nonneg (hr.nonneg gc hl x) (by positivity))
    (fun x q _ h => by
      have zero := hr.zero_block gc hl P q h q.end_mem_support z.property
      have e := hl.cost_zero q zero
      rw [zero, mul_zero, add_zero, add_zero, e])
    (fun _ _ _ q _ _ e h he => F.leaving gc hl hr short z q e h he)
    p (fun _ _ => Set.mem_univ _)
  rw [F.diag gc hl, zero_add, add_zero, ← distance_eq hp] at H
  simpa only [D, (F.fixed a).2, (F.fixed z).2] using H

/-- One deterministic contraction from a chosen set of parameters. -/
theorem contract (gc : G.Connected) (hl : Lengths G l) (hk : K.Nonempty)
    (P : Parameters b t) (sc : Scattering G l b t) :
    ∃ f : V → K, Contracts G l K P.stretch f := by
  obtain ⟨r, hr⟩ := exists_nearest G l hk
  obtain ⟨f, F, short⟩ := assignment gc hl hk hr P sc
  exact ⟨f, F.contracts gc hl hr short⟩

/-- A uniform stretch factor chosen before the graph, edge lengths
and terminals. Only the two scattering parameters enter the choice. -/
theorem terminal_contractions (b : ℝ) (hb : 1 ≤ b) (t : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (V : Type u) [Fintype V] (G : SimpleGraph V), G.Connected →
      ∀ l : V → V → ℝ, Lengths G l → Scattering G l b t →
      ∀ K : Set V, K.Nonempty → ∃ f : V → K, Contracts G l K B f := by
  obtain ⟨P⟩ := Parameters.feasible hb t
  exact ⟨P.stretch, P.stretch_ge, fun _ _ _ gc _ hl sc _ hk => contract gc hl hk P sc⟩

#print axioms Nearest.zero_block
#print axioms Final.block
#print axioms Final.leaving
#print axioms Final.contracts
#print axioms contract
#print axioms terminal_contractions

end GNRS.Steiner
