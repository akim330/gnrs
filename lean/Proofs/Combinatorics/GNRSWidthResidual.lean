import Proofs.Combinatorics.GNRSWidthPool

/-!
# Nonnegative residual costs for the station comparison

The modular support furnished by the assembly argument preserves
all integrals determined by one-masses. Applying it to two unit
rows also proves the pointwise modular identity. Thus the residual
is itself submodular and, by nonnegativity, subadditive on unions.
-/

noncomputable section
open scoped Classical
namespace GNRS.Width
open Assembly Finset

variable {V : Type*} {B A : Set V} {π : V → V} {D : V → V → ℝ}
  {f u : V → ℝ} {p q v w : V} {F : (V → Bool) → ℝ}
  {L N : Law V} {a η : ℝ} {b c : V → Bool}

/-- Cost after subtracting the greedy modular support. -/
structure Residual (B : Set V) (f : V → ℝ) (F : (V → Bool) → ℝ) : Prop where
  reads : Law.Reads B F
  sub : Law.Submodular F
  nn : ∀ b, 0 ≤ F b
  zero : ∀ b, Law.Nested B f b → F b = 0

/-- Two unit rows. -/
private def pairLaw (b c : V → Bool) : Law V where
  Ω := Bool
  finite := inferInstance
  w _ := 1
  pos _ := zero_le_one
  bit t := if t then b else c

private theorem pair_integral (b c : V → Bool) (F : (V → Bool) → ℝ) :
    (pairLaw b c).integral F = F b + F c := by
  change (∑ t : Bool, 1 * F (if t then b else c)) = _
  simp

theorem modular_rows (h : Law.ModularData B F) (b c : V → Bool) :
    F (b ⊔ c) + F (b ⊓ c) = F b + F c := by
  rw [← pair_integral, ← pair_integral b c]
  refine h _ _ rfl ?_
  intro p _
  change (∑ t : Bool, if (if t then (b ⊔ c) else (b ⊓ c)) p then (1 : ℝ) else 0) =
    ∑ t : Bool, if (if t then b else c) p then (1 : ℝ) else 0
  rw [Fintype.sum_bool, Fintype.sum_bool]
  simp only [↓reduceIte, Bool.false_eq_true, Pi.sup_apply, Pi.inf_apply]
  cases b p <;> cases c p <;> norm_num

theorem residual_support [Fintype V] (f : V → ℝ) (read : Law.Reads B F)
    (sub : Law.Submodular F) :
    ∃ K, Law.ModularData B K ∧ Residual B f (F - K) := by
  have transfer : ∃ K, Law.ModularData B K ∧ Law.Reads B K ∧ (∀ b, K b ≤ F b) ∧
      ∀ b, Law.Nested B f b → K b = F b := by
    simpa using Law.support f B.toFinset F (by simpa using read) sub
  obtain ⟨K, mod, rk, le, eq⟩ := transfer
  refine ⟨K, mod, ?_, ?_, fun b => sub_nonneg.mpr (le b), ?_⟩
  · intro b c h
    simp only [Pi.sub_apply, read b c h, rk b c h]
  · intro b c
    simp only [Pi.sub_apply]
    linarith only [modular_rows mod b c, sub b c]
  · intro b hb
    simp only [Pi.sub_apply, eq b hb, sub_self]

/-- Compare residuals only, provided the full modular data agree. -/
theorem below_of_residual [Fintype V] (f : V → ℝ) (hm : L.mass = N.mass)
    (h1 : ∀ p ∈ B, L.oneMass p = N.oneMass p)
    (compare : ∀ F, Residual B f F → L.integral F ≤ N.integral F) : L.Below N B := by
  intro F read sub
  obtain ⟨K, mod, good⟩ := residual_support f read sub
  have h := compare _ good
  have eq (M : Law V) : M.integral (F - K) = M.integral F - M.integral K := by
    simp only [Law.integral, Pi.sub_apply, mul_sub, sum_sub_distrib]
  rw [eq, eq, mod L N hm h1] at h
  linarith only [h]

namespace Residual

theorem cap (h : Residual B f F) (nested : Law.Nested B f b) : F (b ⊓ c) ≤ F c := by
  linarith only [h.sub b c, h.nn (b ⊔ c), h.zero b nested]

theorem subadd (h : Residual B f F) (b c : V → Bool) : F (b ⊔ c) ≤ F b + F c := by
  linarith only [h.sub b c, h.nn (b ⊓ c)]

theorem union (h : Residual B f F) (s : Finset V) (C : V → V → Bool) :
    F (s.sup C) ≤ ∑ v ∈ s, F (C v) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [sup_empty, sum_empty]
    exact (h.zero _ (fun _ _ _ _ _ e => by cases e)).le
  | insert v s out ih =>
    rw [sup_insert, sum_insert out]
    exact (h.subadd _ _).trans (add_le_add le_rfl ih)

/-- Cover each active group by a subset of the old pattern. -/
theorem groups [Fintype V] (h : Residual B f F) (anc : ∀ p ∈ B, π p ∈ A)
    (b : V → Bool) (cost : V → ℝ)
    (one : ∀ v ∈ A, ∃ c, F c ≤ cost v ∧
      (∀ p ∈ B, c p = true → b p = true) ∧
      (∀ p ∈ B, π p = v → b p = true → c p = true)) :
    F b ≤ ∑ v ∈ A.toFinset, cost v := by
  have pick (v : V) : ∃ c, v ∈ A → F c ≤ cost v ∧
      (∀ p ∈ B, c p = true → b p = true) ∧
      (∀ p ∈ B, π p = v → b p = true → c p = true) := by
    by_cases hv : v ∈ A
    · obtain ⟨c, hc⟩ := one v hv
      exact ⟨c, fun _ => hc⟩
    · exact ⟨b, fun e => (hv e).elim⟩
  choose C hc using pick
  have eq : Set.EqOn b (A.toFinset.sup C) B := by
    intro p hp
    have iff : (A.toFinset.sup C) p = true ↔ ∃ v ∈ A, C v p = true := by
      simp only [Finset.sup_apply, show true = (⊤ : Bool) from rfl,
        Finset.sup_eq_top_iff, Set.mem_toFinset]
    apply Bool.eq_iff_iff.mpr
    rw [iff]
    constructor
    · intro hit
      exact ⟨_, anc _ hp, (hc _ (anc _ hp)).2.2 _ hp rfl hit⟩
    · rintro ⟨v, hv, hit⟩
      exact (hc _ hv).2.1 _ hp hit
  rw [h.reads _ _ eq]
  exact (h.union _ _).trans (sum_le_sum fun v hv => (hc v (Set.mem_toFinset.mp hv)).1)

#print axioms Residual
#print axioms pair_integral
#print axioms modular_rows
#print axioms residual_support
#print axioms below_of_residual
#print axioms cap
#print axioms subadd
#print axioms union
#print axioms groups

end Residual
end GNRS.Width
