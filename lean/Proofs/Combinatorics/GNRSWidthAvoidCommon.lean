module

public import Proofs.Combinatorics.GNRSWidthAvoidRoutes

/-!
# A uniform lower bound in every common bag

Apply `Decomposition.common_pair` to the same law in both arguments.
The temporary estimate determines the relative partition diameter at
a run launch. The resulting factor depends on the bag size, order
threshold, fresh amplitude and slot count, before choosing the graph.
-/

@[expose] public section

noncomputable section
namespace GNRS.Width.Display
open SimpleGraph Problem Assembly Avoid Chop

universe u

/-- The geometric common-bag conclusion of `sub:widthbag` in
`Papers/gnrs-article.tex` given the finite schedule interface. -/
theorem common (k : ℕ) (a α : ℝ) (N : ℕ)
    (hk : 0 < k) (ha : 0 < α) (small : α ≤ 1) (hn : 0 < N) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (V : Type u) [Fintype V] (G : SimpleGraph V) (n : ℕ) (T : Decomposition G n)
        (l : V → V → ℝ) (h : V → ℝ) (P : Display T l h k a), Pieces T k →
        P.PairEngine α N (4 * k.choose 2) →
        ∃ L : Law P.X, P.Compatible L ∧ ∀ i, ∀ x ∈ T.bag i, ∀ y ∈ T.bag i,
          c * distance G l x y ≤ L.cost (.inl x) (.inl y) := by
  obtain ⟨cfgT⟩ := parameters k (perScale k a)
    (show 0 < α/16 by positivity) zero_le_one (show (0:ℝ) < 1/2 by norm_num)
  let direct := (1/(k:ℝ)*(1/2)) * cfgT.δ / N
  have hd : 0 < direct := by
    have := cfgT.positive
    unfold direct
    positivity
  let γ := min (1/8) (direct/(8*upper k))
  have hg : 0 < γ := lt_min (by norm_num) (div_pos hd (mul_pos (by norm_num) (upper_pos k)))
  have hg' : γ ≤ 1/8 := min_le_left _ _
  have hr := radius_pos k
  obtain ⟨cfgF⟩ := parameters k (perScale k a)
    (show 0 < α*radius k*γ/2 by positivity) zero_le_one (show (0:ℝ) < 1/2 by norm_num)
  let frozen := prob (k+1) * (1/2) * cfgF.δ / N
  have hf : 0 < frozen := by
    have := cfgF.positive
    have := prob_pos (k+1)
    unfold frozen
    positivity
  refine ⟨min (direct/4) frozen, lt_min (by positivity) hf, ?_⟩
  intro V _ G n T l h P pieces engine
  obtain ⟨L,fit,temp,run⟩ := P.pair_routes pieces engine cfgT cfgF ha small hg hg'
  let R := P.restrict L
  refine ⟨L,fit,?_⟩
  intro i x hx y hy
  have bound := T.common_pair (geodesic_distance P.hl P.gc) hd.le (upper_pos k)
    hg' (min_le_right _ _) R.nonneg R.triangle (P.upper_cost fit)
    temp run i x hx y hy
  exact bound.trans (max_le le_rfl le_rfl)

end GNRS.Width.Display
