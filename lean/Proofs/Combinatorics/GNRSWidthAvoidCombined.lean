module

public import Proofs.Combinatorics.GNRSWidthAvoidCommon
public import Proofs.Combinatorics.GNRSWidthAvoidTests
public import Proofs.Combinatorics.GNRSWidthAvoidCombine

/-!
# Uniform width constants from the two finite schedules

Choose the launch margin before determining the reservation threshold
and bump width. Choose the later margin only then. This removes any
dependence of the constants on the graph, tree, weights or heights.
This file combines the geometry of `sub:widthsep` and `sub:widthbag`
in `Papers/gnrs-article.tex`. The remaining inputs here are the two
finite schedule interfaces on the display.
-/

@[expose] public section

noncomputable section
namespace GNRS.Width.Display
open SimpleGraph Problem Assembly Avoid

universe u

theorem combined (k : ℕ) (a α : ℝ) (N : ℕ)
    (hk : 0 < k) (ha : 0 < α) (small : α ≤ 1) (hn : 0 < N) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (V : Type u) [Fintype V] (G : SimpleGraph V) (n : ℕ) (T : Decomposition G n)
        (l : V → V → ℝ) (h : V → ℝ) (P : Display T l h k a), Pieces T k →
        P.PairEngine α N (4 * k.choose 2) → P.SeparatorEngine α N →
        Extend.WidthLaw (distance G l) h a c (upper k) := by
  obtain ⟨c,hc,commonLaw⟩ := common.{u} k a α N hk ha small hn
  obtain ⟨cfgL⟩ := parameters k (perScale k a) ha zero_le_one (show (0:ℝ) < 1/2 by norm_num)
  have hK := zero_lt_one.trans_le (threshold_one k hn cfgL.positive)
  have hr := radius_pos k
  obtain ⟨cfg⟩ := parameters k (perScale k a)
    (show 0 < α*radius k*(1/(10*(200*threshold k N cfgL.δ)))/12 by positivity)
    zero_le_one (show (0:ℝ) < 1/4 by norm_num)
  let C := retirementLoss k N cfgL.δ cfg.δ
  have hC : 1 ≤ C := retirementLoss_one k hn cfgL.positive cfg.δ
  refine ⟨combinedFactor k c C, combinedFactor_pos k hc C, ?_⟩
  intro V _ G n T l h P W pairs sep
  obtain ⟨L,fit,direct⟩ := commonLaw V G n T l h P W pairs
  obtain ⟨o,ho⟩ := W.bag_nonempty P.gc 0
  obtain ⟨E,good,all⟩ := P.tests W ho sep ha small hn cfgL cfg
  exact P.mix hc.le (zero_le_one.trans hC) fit good direct (P.edges all)

end GNRS.Width.Display
