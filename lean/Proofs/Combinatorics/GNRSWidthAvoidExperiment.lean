import Proofs.Combinatorics.GNRSWidthAvoidNear

/-!
# One separator experiment for a complete launch

For `sub:widthsep` of `Papers/gnrs-article.tex`, only the dyadic scales
immediately below a positive launch distance are required. Choose the
partitions at these scales independently and draw one common coefficient
grid fine enough for both the launch and later tests. All fields and
test stations are quantified after the noise law is fixed.
-/

noncomputable section
open scoped Classical
namespace GNRS.Width.Avoid
open Finset

variable {X : Type*} {p q τ : ℝ}

theorem launch_scales [Fintype X] (r : X → ℝ) :
    ∃ J : Finset ℤ, ∀ x, 0 < r x → ∃ z : J, 2^z.val ≤ r x ∧ r x < 2*2^z.val := by
  have one (x : X) : ∃ j : ℤ, 0 < r x → 2^j ≤ r x ∧ r x < 2*2^j := by
    by_cases hx : 0 < r x
    · obtain ⟨j,lo,hi⟩ := exists_mem_Ico_zpow hx (by norm_num : (1:ℝ) < 2)
      rw [zpow_add₀ (by norm_num : (2:ℝ) ≠ 0), zpow_one, mul_comm] at hi
      exact ⟨j, fun _ => ⟨lo,hi⟩⟩
    · exact ⟨0,fun h => (hx h).elim⟩
  choose j h using one
  exact ⟨univ.image j, fun x hx => ⟨⟨j x, mem_image_of_mem _ (mem_univ x)⟩, h x hx⟩⟩

/-- Form one outer trial of partitions at all scales. Scales not in
the finite set need no geometric guarantees. -/
theorem outer {D : X → X → ℝ} (J : Finset ℤ) (hτ : 0 < τ)
    (partitions : ∀ s : ℝ, 0 < s → ∃ Q, PaddingTrial D p q s Q) :
    ∃ U : Trial (ℤ → X → X),
      U.All (fun label => ∀ z : J, Parts D (τ*2^z.val) (label z.val)) ∧
      ∀ (z : J) (x : X), q ≤ U.chance
        (fun label => Padded D p (τ*2^z.val) x (label z.val)) := by
  choose Q good using fun z : J => partitions (τ*2^z.val) (by positivity)
  let lift (w : J → X → X) (j : ℤ) := if hj : j ∈ J then w ⟨j,hj⟩ else id
  have at_scale (w : J → X → X) (z : J) : lift w z.val = w z := by
    unfold lift
    rw [dite_eq_left z.property]
  refine ⟨(Trial.independent Q).map lift, ?_, ?_⟩
  · intro i z
    change Parts D _ (lift _ z.val)
    rw [at_scale]
    exact (good z).parts (i z)
  intro z x
  rw [Trial.chance_map]
  simp only [at_scale]
  unfold Trial.chance
  exact ((good z).pad x).trans_eq (Trial.marginal Q z
    (fun label => if Padded D p (τ*2^z.val) x label then 1 else 0)).symm

variable [PseudoMetricSpace X] [Fintype X] {k m : ℕ} {r H R : X → ℝ}
  {A B : Set X} {π : X → X} {M b a : ℝ}

theorem Launch.experiment (L : Launch B r) (S : Station dist H R A B π k m M b)
    (cfgL : Parameters k m a 1 (1/2)) (cfg : Parameters k m (a*p*τ/12) 1 (1/4))
    (hM : 0 < M) (ha : 0 < a) (small : a ≤ 1)
    (hτ : 0 < τ) (narrow : τ ≤ 1) (hp : 0 < p) (hp' : p ≤ 1/8)
    (partitions : ∀ s : ℝ, 0 < s → ∃ Q, PaddingTrial (dist : X → X → ℝ) p q s Q) :
    ∃ Q : Trial (X → ℝ), Q.All (Free dist B) ∧
      ∀ h0, Prepared dist H h0 a →
        (∀ x, 0 < r x → 1/2 ≤ Q.chance (Pass h0 a B x (cfgL.δ * r x))) ∧
        ∀ x C A' π', Station dist H R A' C π' k m M b →
          ∀ t, 0 < t → t ≤ r x → (∀ z ∈ A', |H x - H z| ≤ dist x z) →
            Split dist r A' C π' τ t x →
            q * (1/2) ≤ Q.chance (Pass h0 a C x (cfg.δ*t)) := by
  obtain ⟨J,scales⟩ := launch_scales r
  obtain ⟨U,parts,pad⟩ := outer J hτ partitions
  let n := max cfgL.n₀ cfg.n₀
  let draw (label : ℤ → X → X) := samples n J r label τ
  refine ⟨U.bind draw, ?_, ?_⟩
  · exact U.bind_all fun i => L.valid J n _ hτ.le
  intro h0 base
  constructor
  · intro x pos
    rw [Trial.chance_bind]
    apply U.le
    intro i
    conv_lhs => rw [show (1:ℝ)/2 = 1-1/2 by norm_num]
    exact L.own cfgL S (le_max_left _ _) hM ha small hτ.le base pos
  intro x C A' π' Sc t ht mon lip geom
  obtain ⟨z,lo,hi⟩ := scales x (ht.trans_le mon)
  apply U.chance_cond (pad z x) (by norm_num)
  intro i padded
  exact L.gap cfg Sc (le_max_right _ _) hM ha small hτ narrow hp hp'
    base ht mon lip geom z lo hi (parts i z) padded

#print axioms launch_scales
#print axioms outer
#print axioms Launch.experiment

end GNRS.Width.Avoid
