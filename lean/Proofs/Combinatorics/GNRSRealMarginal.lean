import Proofs.Combinatorics.GNRSRealShifts

/-!
# A finite shared shift with exact marginal probabilities

In §9 of `Research/GNRSChangingLengths.md` the same translate of ℤ is
used for every level at every vertex. It suffices to reproduce the
uniform distribution on the finitely many thresholds given by fractional
parts of interval endpoints. The strict threshold convention is important:
a shift can land exactly on one of these endpoints with positive mass.

We construct a finite distribution directly by Mathlib's
`Finset.induction_on_max`, giving each interval between consecutive
thresholds its length as mass at the left endpoint. This also covers
the cases of no thresholds and intervals of length zero or one.
-/

noncomputable section
namespace GNRS.Shifts
open Finset

/-- Uniform mass below each requested threshold in `[0,b]`, with support
contained in `[0,b)` and total mass `b`. -/
lemma finite_grid (S : Finset ℝ) {b : ℝ} (hb : 0 ≤ b)
    (hS : ∀ x ∈ S, x ∈ Set.Icc 0 b) :
    ∃ (Ω : Finset ℝ) (m : ℝ → ℝ),
      (∀ θ ∈ Ω, θ ∈ Set.Ico 0 b ∧ 0 ≤ m θ) ∧
      (∑ θ ∈ Ω, m θ) = b ∧ ∀ x ∈ S, (∑ θ ∈ Ω with θ < x, m θ) = x := by
  classical
  induction S using Finset.induction_on_max generalizing b with
  | empty =>
    rcases hb.eq_or_lt with rfl | h
    · exact ⟨∅, fun _ => 0, by simp⟩
    · exact ⟨{0}, fun _ => b, by simp [h, hb]⟩
  | insert y S hy ih =>
    obtain ⟨hy₀, hyb⟩ := hS y (mem_insert_self ..)
    obtain ⟨Ω, m, hm, ht, hΩ⟩ := ih hy₀ fun x hx =>
      ⟨(hS x (mem_insert_of_mem hx)).1, (hy x hx).le⟩
    have full : Ω.filter (· < y) = Ω :=
      filter_true_of_mem fun θ hθ => (hm θ hθ).1.2
    have below : ∀ x ∈ insert y S, (∑ θ ∈ Ω with θ < x, m θ) = x := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · rwa [full]
      · exact hΩ x hx
    rcases hyb.eq_or_lt with rfl | hyb'
    · exact ⟨Ω, m, hm, ht, below⟩
    -- Extend the row by its last interval. All thresholds are at or
    -- below y, so their strict lower masses are untouched.
    let m' := fun θ => if θ = y then b - y else m θ
    have hne : y ∉ Ω := fun hyΩ => lt_irrefl _ (hm y hyΩ).1.2
    have same (θ : ℝ) (hθ : θ ∈ Ω) : m' θ = m θ :=
      ite_eq_right (hm θ hθ).1.2.ne
    refine ⟨insert y Ω, m', ?_, ?_, ?_⟩
    · intro θ hθ
      rcases mem_insert.mp hθ with rfl | hθ
      · exact ⟨⟨hy₀, hyb'⟩, by simpa [m'] using sub_nonneg.mpr hyb⟩
      · rw [same θ hθ]
        obtain ⟨⟨h₀,h₁⟩,h₂⟩ := hm θ hθ
        exact ⟨⟨h₀,h₁.trans hyb'⟩, h₂⟩
    · rw [sum_insert hne, sum_congr (s₂ := Ω) rfl same, ht]
      simp [m']
    · intro x hx
      have hxy : x ≤ y := (mem_insert.mp hx).elim (fun h => h.le) (fun h => (hy x h).le)
      rw [filter_insert, ite_eq_right hxy.not_gt]
      refine Eq.trans ?_ (below x hx)
      exact sum_congr rfl fun θ hθ => same θ (mem_filter.mp hθ).1

/-- The shifted ceiling jumps exactly on a strict threshold at the
fractional part. The formula is valid at zero and at every boundary. -/
lemma ceil_shift (x : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1) :
    (⌈x - θ⌉ : ℝ) = (⌊x⌋ : ℝ) + if θ < Int.fract x then 1 else 0 := by
  have h := Int.fract_nonneg x
  have h' := Int.fract_lt_one x
  unfold Int.fract at h h' ⊢
  split
  · rename_i ht
    have he : ⌈x - θ⌉ = ⌊x⌋ + 1 := by
      rw [Int.ceil_eq_iff, Int.cast_add, Int.cast_one]
      constructor <;> linarith only [ht, h', hθ.1]
    rw [he, Int.cast_add, Int.cast_one]
  · rename_i ht
    have he : ⌈x - θ⌉ = ⌊x⌋ := by
      rw [Int.ceil_eq_iff]
      constructor <;> linarith only [ht, h, hθ.2]
    rw [he, add_zero]

/-- Match the expectations of all shifted ceilings in one finite family. -/
theorem ceiling_law (D : Finset ℝ) :
    ∃ (Ω : Finset ℝ) (m : ℝ → ℝ),
      (∀ θ ∈ Ω, θ ∈ Set.Ico 0 1 ∧ 0 ≤ m θ) ∧
      (∑ θ ∈ Ω, m θ) = 1 ∧
      ∀ x ∈ D, (∑ θ ∈ Ω, m θ * (⌈x - θ⌉ : ℝ)) = x := by
  obtain ⟨Ω, m, hm, ht, hΩ⟩ := finite_grid (D.image Int.fract) zero_le_one (by
    intro x hx
    obtain ⟨y, _, rfl⟩ := mem_image.mp hx
    exact ⟨Int.fract_nonneg y, (Int.fract_lt_one y).le⟩)
  refine ⟨Ω, m, hm, ht, ?_⟩
  intro x hx
  calc
    _ = ∑ θ ∈ Ω, (m θ * (⌊x⌋ : ℝ) + if θ < Int.fract x then m θ else 0) := by
      apply sum_congr rfl
      intro θ hθ
      rw [ceil_shift x (hm θ hθ).1, mul_add, mul_ite, mul_one, mul_zero]
    _ = x := by
      rw [sum_add_distrib, ← sum_mul, ht, one_mul, ← sum_filter,
        hΩ _ (mem_image_of_mem _ hx), Int.floor_add_fract]

/-- For an interval of length at most one, the difference of shifted
ceilings is already an indicator. -/
lemma hit_difference (L : Finset ℕ) (ψ : ℕ → ℝ) (θ : ℝ) {j : ℕ}
    (hψ : ψ j ∈ Set.Icc (0 : ℝ) 1) :
    (⌈start L ψ j + ψ j - θ⌉ : ℝ) - ⌈start L ψ j - θ⌉ =
      if hit L ψ θ j then 1 else 0 := by
  have hlo : ⌈start L ψ j - θ⌉ ≤ ⌈start L ψ j + ψ j - θ⌉ :=
    Int.ceil_mono (by linarith only [hψ.1])
  have hhi : ⌈start L ψ j + ψ j - θ⌉ ≤ ⌈start L ψ j - θ⌉ + 1 := by
    rw [← Int.ceil_add_one]
    exact Int.ceil_mono (by linarith only [hψ.2])
  split
  · rename_i h
    unfold hit at h
    have he := hhi.antisymm (by omega)
    rw [he, Int.cast_add, Int.cast_one, add_sub_cancel_left]
  · rename_i h
    unfold hit at h
    rw [hlo.antisymm (le_of_not_gt h), sub_self]

/-- For all vertices and levels together, choose one finite distribution
of shifts. It gives exactly the prescribed probability at each index. -/
theorem shared_law {V : Type*} [Fintype V] (L : Finset ℕ) (ψ : V → ℕ → ℝ)
    (hψ : ∀ v j, j ∈ L → ψ v j ∈ Set.Icc (0 : ℝ) 1) :
    ∃ (Ω : Finset ℝ) (m : ℝ → ℝ),
      (∀ θ ∈ Ω, θ ∈ Set.Ico 0 1 ∧ 0 ≤ m θ) ∧
      (∑ θ ∈ Ω, m θ) = 1 ∧
      ∀ v j, j ∈ L → (∑ θ ∈ Ω with hit L (ψ v) θ j, m θ) = ψ v j := by
  classical
  let D := (univ : Finset V) ×ˢ L
  let f := fun p : V × ℕ => start L (ψ p.1) p.2
  let g := fun p : V × ℕ => f p + ψ p.1 p.2
  obtain ⟨Ω, m, hm, ht, hΩ⟩ := ceiling_law (D.image f ∪ D.image g)
  refine ⟨Ω, m, hm, ht, ?_⟩
  intro v j hj
  have h : (v,j) ∈ D := mem_product.mpr ⟨mem_univ _, hj⟩
  have hl := hΩ _ (mem_union_left _ (mem_image_of_mem f h))
  have hr := hΩ _ (mem_union_right _ (mem_image_of_mem g h))
  calc
    _ = ∑ θ ∈ Ω, (m θ * (⌈g (v,j) - θ⌉ : ℝ) - m θ * (⌈f (v,j) - θ⌉ : ℝ)) := by
      rw [sum_filter]
      apply sum_congr rfl
      intro θ _
      rw [← mul_sub]
      unfold g f
      rw [hit_difference L (ψ v) θ (hψ v j hj), mul_ite, mul_one, mul_zero]
    _ = ψ v j := by
      rw [sum_sub_distrib, hr, hl]
      exact add_sub_cancel_left _ _

#print axioms finite_grid
#print axioms ceil_shift
#print axioms ceiling_law
#print axioms hit_difference
#print axioms shared_law

end GNRS.Shifts
