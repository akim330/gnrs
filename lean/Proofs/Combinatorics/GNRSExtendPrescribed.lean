import Proofs.Combinatorics.GNRSExtendLocalization
import Proofs.Combinatorics.GNRSExtendDirected
import Proofs.Combinatorics.GNRSExtendShortest

/-!
# From terminal estimates to prescribed heights on the whole graph

These are the two uses of §10 in `Papers/gnrs-article.tex`. For
`sub:components`, the deleted set and covering geodesics may depend on
the edge lengths. For `lem:sphere`, the auxiliary graph and its metric
may also depend on the weighting. The constants are chosen in advance.
-/

noncomputable section
namespace GNRS.Extend
open SimpleGraph Problem Assembly

universe u v

variable {V : Type u} {G : SimpleGraph V} {Z : Set V}
  {β γ c U B : ℝ} {k s : ℕ}

/-- Even when no terminals are deleted, the factor produced by
localization remains a valid lower factor. -/
lemma factor_le_left (k : ℕ) (hb : 0 ≤ β) (γ : ℝ) :
    factor k β γ ≤ β := by
  have hp : Chop.prob k ≤ 1 := by
    have h := Fintype.card_pos (α := Chop.Word k)
    exact inv_le_one_of_one_le₀ (by exact_mod_cast h)
  have h₁ : Chop.prob k / 2 ≤ 1 := by linarith only [hp]
  have h₂ : 0 ≤ nearFactor (Chop.alpha k) β := by
    have := Chop.alpha_pos k
    unfold nearFactor
    positivity
  have h₃ : Chop.alpha k * Real.exp (-4) ≤ 1 := by
    exact (mul_le_of_le_one_right (Chop.alpha_pos k).le
      (Real.exp_le_one_iff.mpr (by norm_num))).trans ((Chop.alpha_le k).trans (by norm_num))
  have h₄ := mul_le_of_le_one_left hb h₃
  unfold factor rate
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 3)).mpr
  apply (min_le_left _ _).trans
  apply (min_le_left _ _).trans
  apply (mul_le_of_le_one_left h₂ h₁).trans
  unfold nearFactor
  linarith only [h₄, hb]

/-- A convenient capped constant for the width realization. -/
def widthFactor (B c U : ℝ) : ℝ := min 1 (c / (512 * (U * B)))

lemma widthFactor_pos (hb : 1 ≤ B) (hc : 0 < c) (hu : 0 < U) :
    0 < widthFactor B c U := by
  have := zero_lt_one.trans_le hb
  exact lt_min zero_lt_one (by positivity)

variable [Fintype V] (gc : G.Connected) (ex : ¬ Minor (⊤ : SimpleGraph (Fin k)) G)

include gc ex

/-- A single factor works with any terminal selection for each
weighting. An empty terminal set needs only the component property. -/
theorem prescribed (hb : 0 < β) (hg : 0 < γ) (hg' : γ ≤ 1)
    (source : ∀ l, Lengths G l → ∃ Z : Set V, Componentwise (G.induce Zᶜ) β ∧
      (Z.Nonempty → ∀ h : V → ℝ, (∀ x y, |h x - h y| ≤ distance G l x y) →
        Ambient (distance G l) Z h γ)) :
    Prescribed G (factor k β γ) := by
  refine ⟨gc, ?_⟩
  intro l hl h hh
  obtain ⟨Z, hcomp, hsource⟩ := source l hl
  rcases Z.eq_empty_or_nonempty with he | hz
  · subst Z
    let e (v : V) : ↥((∅ : Set V)ᶜ) := ⟨v, Set.notMem_empty _⟩
    have H := hcomp.connected_subgraph gc e
      (fun _ _ h => congrArg Subtype.val h) (fun _ _ e => e)
    exact (H.weaken (factor_le_left k hb.le γ)).2 l hl h hh
  exact localize gc hl ex hz hh hg hg' hcomp (hsource hz h hh)

/-- Uniform conclusion for a bounded number of geodesic paths.
A zero-length walk can pad a list of fewer than `s` paths. -/
theorem prescribed_of_paths (hb : 0 < β) (hs : 0 < s)
    (source : ∀ l, Lengths G l → ∃ Z : Set V, Componentwise (G.induce Zᶜ) β ∧
      ∃ (a b : Fin s → V) (p : ∀ i, G.Walk (a i) (b i)),
        (∀ i, Signed.Minimizes l (p i)) ∧ ∀ x ∈ Z, ∃ i, x ∈ (p i).support) :
    Prescribed G (factor k β (1 / (8 * (s : ℝ)))) := by
  have hp : (1 : ℝ) ≤ s := by exact_mod_cast hs
  apply prescribed gc ex hb (by positivity)
    (by rw [one_div]; exact inv_le_one_of_one_le₀ (by linarith only [hp]))
  intro l hl
  obtain ⟨Z, hcomp, a, b, p, hm, cover⟩ := source l hl
  exact ⟨Z, hcomp, fun _ _ hh => shortest_paths gc hl hs hh a b p hm cover⟩

/-- Uniform conclusion for terminal metrics with bounded distortion
realizations in graphs admitting a common width-law estimate. -/
theorem prescribed_of_width (hb : 0 < β) (hB : 1 ≤ B) (hc : 0 < c) (hu : 0 < U)
    (comp : Componentwise (G.induce Zᶜ) β)
    (source : ∀ l, Lengths G l →
      ∃ (W : Type v) (_ : Fintype W) (K : SimpleGraph W) (m : W → W → ℝ) (e : Z → W),
        Width K (1 / (4 * B)) c U ∧ Lengths K m ∧
        (∀ x y : Z, distance G l x y ≤ distance K m (e x) (e y)) ∧
        ∀ x y : Z, distance K m (e x) (e y) ≤ B * distance G l x y) :
    Prescribed G (factor k β (widthFactor B c U)) := by
  apply prescribed gc ex hb (widthFactor_pos hB hc hu) (min_le_left _ _)
  intro l hl
  refine ⟨Z, comp, ?_⟩
  intro hz h hh
  obtain ⟨W, hW, K, m, e, width, hm, lo, hi⟩ := source l hl
  let := hl.metric gc
  obtain ⟨L, hL, hD, he⟩ := of_width hz hh hc.le hu hB width hm e lo hi
  refine ⟨L, hL, hD, ?_⟩
  intro x hx y hy
  exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (hl.dist_nonneg gc x y)).trans
    (he x hx y hy)

#print axioms factor_le_left
#print axioms widthFactor_pos
#print axioms prescribed
#print axioms prescribed_of_paths
#print axioms prescribed_of_width

end GNRS.Extend
