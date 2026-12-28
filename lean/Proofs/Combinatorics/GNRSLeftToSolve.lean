module

public import Proofs.Combinatorics.GNRSFamily
public import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# The GNRS theorem in the form stated by Left to Solve

This proves the statement of https://lefttosolve.com/p/wp-gnrs-conjecture from
`GNRS.Family.gnrs_family`. The definitions of `IsMinor`, `MinorClosed` and
`weightedDist` and the statement of `main` are copied from
`statements/wp-gnrs-conjecture.lean` in lefttosolve2/open-math-agents
(Apache 2.0), where they are in the namespace `OMA.S_wp_gnrs_conjecture`.

There the weights are nonnegative on edges only, branch sets are finsets, the
constant is at least one, and the target is the sequence space ℓ₁.
-/

@[expose] public section

namespace GNRS.LeftToSolve

/-- `H` is a minor of `G`: there is a minor model of `H` in `G`. -/
def IsMinor {m n : ℕ} (H : SimpleGraph (Fin m)) (G : SimpleGraph (Fin n)) : Prop :=
  ∃ B : Fin m → Finset (Fin n),
    (∀ i, (B i).Nonempty) ∧
    (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
    (∀ i, (G.induce ((B i : Finset (Fin n)) : Set (Fin n))).Connected) ∧
    (∀ i j, H.Adj i j → ∃ u ∈ B i, ∃ v ∈ B j, G.Adj u v)

/-- A family of finite graphs is minor-closed. -/
def MinorClosed (F : ∀ n : ℕ, SimpleGraph (Fin n) → Prop) : Prop :=
  ∀ (m n : ℕ) (H : SimpleGraph (Fin m)) (G : SimpleGraph (Fin n)), F n G → IsMinor H G → F m H

/-- The weighted shortest path distance: the least total weight of a walk from `u` to `v`. -/
noncomputable def weightedDist {n : ℕ} (G : SimpleGraph (Fin n)) (w : Sym2 (Fin n) → ℝ)
    (u v : Fin n) : ℝ :=
  ⨅ p : G.Walk u v, (p.edges.map w).sum

theorem isMinor_of_family {m n : ℕ} {H : SimpleGraph (Fin m)} {G : SimpleGraph (Fin n)}
    (h : Family.IsMinor H G) : IsMinor H G := by
  classical
  obtain ⟨B, ne, conn, disj, adj⟩ := h
  refine ⟨fun i => (B i).toFinset, fun i => Set.toFinset_nonempty.mpr (ne i),
    fun i j hij => Set.disjoint_toFinset.mpr (disj i j hij), fun i => ?_, fun i j hij => ?_⟩
  · rw [Set.coe_toFinset]
    exact conn i
  · obtain ⟨u, hu, v, hv, huv⟩ := adj i j hij
    exact ⟨u, Set.mem_toFinset.mpr hu, v, Set.mem_toFinset.mpr hv, huv⟩

/-- Weights on edges, extended to all pairs. Negative values off the edges become zero. -/
noncomputable def length {n : ℕ} (w : Sym2 (Fin n) → ℝ) (u v : Fin n) : ℝ :=
  max (w s(u, v)) 0

theorem walkLength_eq {n : ℕ} {G : SimpleGraph (Fin n)} {w : Sym2 (Fin n) → ℝ}
    (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e) {u v : Fin n} (p : G.Walk u v) :
    Family.walkLength (length w) p = (p.edges.map w).sum := by
  induction p with
  | nil => simp [Family.walkLength_nil]
  | cons h p ih =>
    rw [Family.walkLength_cons, ih, SimpleGraph.Walk.edges_cons, List.map_cons, List.sum_cons,
      length, max_eq_left (hw _ ((SimpleGraph.mem_edgeSet G).mpr h))]

theorem weightedDist_eq {n : ℕ} {G : SimpleGraph (Fin n)} {w : Sym2 (Fin n) → ℝ}
    (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e) (u v : Fin n) :
    weightedDist G w u v = Family.weightedDist G (length w) u v := by
  unfold weightedDist Family.weightedDist
  simp only [walkLength_eq hw]
  rfl

/-- Finitely many real coordinates, followed by zeros, as a point of the sequence space ℓ₁. -/
noncomputable def toSeq {d : ℕ} (x : Fin d → ℝ) : lp (fun _ : ℕ => ℝ) 1 :=
  ∑ i : Fin d, lp.single 1 (i : ℕ) (x i)

theorem norm_toSeq {d : ℕ} (x : Fin d → ℝ) : ‖toSeq x‖ = ∑ i, |x i| := by
  let g : ℕ → ℝ := fun k => if h : k < d then x ⟨k, h⟩ else 0
  have hg (i : Fin d) : g i = x i := by simp [g]
  have sum_eq : toSeq x = ∑ k ∈ Finset.range d, lp.single 1 k (g k) := by
    rw [Finset.sum_range]
    simp only [toSeq, hg]
  have key := lp.norm_sum_single (E := fun _ : ℕ => ℝ) (p := 1) (by simp) g (Finset.range d)
  rw [← sum_eq] at key
  simpa [Finset.sum_range, hg] using key

theorem norm_toSeq_sub {d : ℕ} (x y : Fin d → ℝ) :
    ‖toSeq x - toSeq y‖ = Family.l1Dist x y := by
  have : toSeq x - toSeq y = toSeq (fun i => x i - y i) := by
    simp [toSeq, ← Finset.sum_sub_distrib]
  rw [this, norm_toSeq]
  rfl

/-- The GNRS theorem as stated by Left to Solve. -/
theorem main :
    ∀ F : ∀ n : ℕ, SimpleGraph (Fin n) → Prop, MinorClosed F →
      (∃ (n : ℕ) (G : SimpleGraph (Fin n)), ¬ F n G) →
      ∃ c : ℝ, 1 ≤ c ∧
        ∀ (n : ℕ) (G : SimpleGraph (Fin n)), F n G → G.Connected →
          ∀ w : Sym2 (Fin n) → ℝ, (∀ e ∈ G.edgeSet, 0 ≤ w e) →
            ∃ (f : Fin n → lp (fun _ : ℕ => ℝ) 1) (r : ℝ), 0 < r ∧
              ∀ u v : Fin n,
                r * weightedDist G w u v ≤ ‖f u - f v‖ ∧
                ‖f u - f v‖ ≤ c * r * weightedDist G w u v := by
  intro F hF hproper
  obtain ⟨D, hD⟩ := Family.gnrs_family (fun n => {G | F n G})
    (fun m n G H hG hH => hF m n H G hG (isMinor_of_family hH)) hproper
  refine ⟨max 1 D, le_max_left _ _, fun n G hG conn w hw => ?_⟩
  have pos : ∀ u v, 0 ≤ length w u v := fun _ _ => le_max_right _ _
  have symm : ∀ u v, length w u v = length w v u := fun u v => by
    unfold length
    rw [Sym2.eq_swap]
  obtain ⟨d, f, hf⟩ := hD n G hG conn (length w) pos symm
  refine ⟨fun v => toSeq (f v), 1, one_pos, fun u v => ?_⟩
  rw [norm_toSeq_sub, weightedDist_eq hw, one_mul, mul_one]
  exact ⟨(hf u v).1, (hf u v).2.trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (Family.dist_nonneg' pos conn u v))⟩

end GNRS.LeftToSolve
