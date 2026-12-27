import Proofs.Combinatorics.GNRSExtendThree

/-!
# Localization away from terminals

This proves `lem:loc` in §10 of `Papers/gnrs-article.tex` on graphs
excluding a fixed clique, using the proved chopping partitions.
The metric version first separates the role of padding from the
intrinsic component argument. The explicit positive factor depends
only on the two input factors and the order of the excluded clique.
-/

noncomputable section
namespace GNRS.Extend
open SimpleGraph Problem Assembly Metric

variable {V : Type*} {Z : Set V} {h : V → ℝ} {α p β γ : ℝ} {k : ℕ}

/-- Lower bound after the three laws are averaged. The probability
`p` includes the probability of choosing the right parity. -/
def rate (α p β γ : ℝ) : ℝ :=
  min (min (p * nearFactor α β) (p * outFactor α (cutoff α) (γ / 8))) (γ / 2) / 3

lemma rate_pos (ha : 0 < α) (hp : 0 < p) (hb : 0 < β) (hg : 0 < γ) :
    0 < rate α p β γ := by
  have ht : 0 < cutoff α := div_pos ha (by norm_num)
  exact div_pos (lt_min (lt_min (mul_pos hp (nearFactor_pos ha hb))
    (mul_pos hp (outFactor_pos ha ht (by positivity)))) (by positivity)) (by norm_num)

/-- Lower factor on a graph excluding the clique of order `k`. -/
def factor (k : ℕ) (β γ : ℝ) : ℝ := rate (Chop.alpha k) (Chop.prob k / 2) β γ

lemma factor_pos (k : ℕ) (hb : 0 < β) (hg : 0 < γ) : 0 < factor k β γ :=
  rate_pos (Chop.alpha_pos k) (div_pos (Chop.prob_pos k) (by norm_num)) hb hg

lemma factor_le (k : ℕ) (β : ℝ) (hg : γ ≤ 1) : factor k β γ ≤ 1 := by
  unfold factor rate
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 3)).mpr
  exact (min_le_right _ _).trans (by linarith only [hg])

variable [Fintype V]

/-- Localize in any finite metric space with a uniform finite family
of partitions at every radius and a source of laws on small cells. -/
theorem metric_localize [MetricSpace V] {Ω : Type} [Fintype Ω]
    (ha : 0 < α) (hu : α ≤ 1) (part : Partitions V Ω α)
    (hp : 0 < p) (ht : (∑ _ : Bool × Ω, p) = 1)
    (hz : Z.Nonempty) (hh : ∀ x y, |h x - h y| ≤ dist x y)
    (hg : 0 < γ) (hg' : γ ≤ 1)
    (laws : SmallLaw (fun x => infDist x Z) h β) (ambient : Ambient dist Z h γ) :
    ∃ L : Law V, (∀ x y, L.oneMass x - L.oneMass y = h x - h y) ∧
      ∀ x y, rate α p β γ * dist x y ≤ L.cost x y ∧ L.cost x y ≤ dist x y := by
  obtain ⟨A, ha', ua, loA⟩ := short_range hh (inf_lip Z) ha hu part hp ht laws
  have ht' : 0 < cutoff α := div_pos ha (by norm_num)
  have hu' : cutoff α ≤ 1 := by unfold cutoff; linarith only [hu]
  have he : 0 < γ / 8 := by positivity
  obtain ⟨B, hb', ub, loB⟩ :=
    intermediate_range hh (inf_lip Z) ha hu part hp ht ht' hu' he
  obtain ⟨C, hc', uc, loC⟩ := terminal_range hz hg hg' ambient
  obtain ⟨L, hm, hd, hl⟩ := thirds A B C ha' hb' hc' ua ub uc
  refine ⟨L, hm, fun x y => ⟨?_, hd x y⟩⟩
  rw [hl, rate, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (three A B C loA loB loC x y) (by norm_num)

/-- The graph formulation uses arbitrary positive lengths, no
subdivision or normalization, and the intrinsic prescribed-height
property of each component of the complement. -/
theorem localize {G : SimpleGraph V} {l : V → V → ℝ}
    (gc : G.Connected) (hl : Lengths G l)
    (ex : ¬ Minor (⊤ : SimpleGraph (Fin k)) G) (hz : Z.Nonempty)
    (hh : ∀ x y, |h x - h y| ≤ distance G l x y)
    (hg : 0 < γ) (hg' : γ ≤ 1)
    (comp : Componentwise (G.induce Zᶜ) β) (ambient : Ambient (distance G l) Z h γ) :
    ∃ L : Law V, (∀ x y, L.oneMass x - L.oneMass y = h x - h y) ∧
      ∀ x y, factor k β γ * distance G l x y ≤ L.cost x y ∧
        L.cost x y ≤ distance G l x y := by
  let := hl.metric gc
  have laws : SmallLaw (fun x => infDist x Z) h β := by
    intro T R hr diam away
    apply inside_of_components gc hl hh comp hr diam
    intro x hx z hz
    have he : infDist x Z ≤ distance G l x z := infDist_le_dist_of_mem hz
    linarith only [hr, away x hx, he]
  exact metric_localize (Chop.alpha_pos k) ((Chop.alpha_le k).trans (by norm_num))
    (graph_partitions gc hl ex) (div_pos (Chop.prob_pos k) (by norm_num)) (total k)
    hz hh hg hg' laws ambient

#print axioms rate_pos
#print axioms factor_pos
#print axioms factor_le
#print axioms metric_localize
#print axioms localize

end GNRS.Extend
