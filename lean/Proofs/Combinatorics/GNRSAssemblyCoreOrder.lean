import Proofs.Combinatorics.GNRSAssemblyCoreLift

/-!
# Comparing laws by their off-chain masses

For `lem:compare` in §7 of `Papers/gnrs-article.tex`, remove a modular
support of a submodular test along the chain of a scalar `u`. We choose
a minimum vertex at each step. The loss on deleting that bit is at
least the loss on deleting it from the full set, with equality on
all monotone rows. The resulting nonnegative remainder vanishes on
the sweep, even in the presence of ties.

Thus equal total and individual masses and domination of every pattern
outside the chain suffice for submodular domination on an adhesion.
-/

noncomputable section
namespace GNRS.Assembly.Law
open Finset
open scoped Classical

variable {V : Type*} {L M : Law V} {X : Set V} {u : V → ℝ}

/-- A row whose one-set is an upper set for the height preorder. -/
def Nested (X : Set V) (u : V → ℝ) (a : V → Bool) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, u x ≤ u y → a x = true → a y = true

/-- A test is determined by the modular data on the specified vertices. -/
def ModularData (X : Set V) (K : (V → Bool) → ℝ) : Prop :=
  ∀ L M : Law V, L.mass = M.mass → (∀ x ∈ X, L.oneMass x = M.oneMass x) →
    L.integral K = M.integral K

/-- Greedy modular support on a finite interface. -/
theorem support (u : V → ℝ) (s : Finset V) (F : (V → Bool) → ℝ)
    (hf : Reads s F) (hs : Submodular F) :
    ∃ K, ModularData s K ∧ Reads s K ∧ (∀ a, K a ≤ F a) ∧
      ∀ a, Nested s u a → K a = F a := by
  induction s using Finset.strongInductionOn generalizing F with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h | h
    · subst s
      refine ⟨F, ?_, hf, fun _ => le_rfl, fun _ _ => rfl⟩
      intro L M hm _
      have same (a : V → Bool) : F a = F (fun _ => false) := hf _ _ (by simp)
      simp only [integral, same, ← sum_mul]
      exact congrArg (· * F (fun _ => false)) hm
    obtain ⟨x,hx,hmin⟩ := s.exists_min_image u h
    let off (a : V → Bool) (v : V) := if v = x then false else a v
    let G (a : V → Bool) := F (off a)
    have hg : Reads (s.erase x) G := by
      intro a b hab
      apply hf
      intro y hy
      by_cases e : y = x
      · simp [off,e]
      · exact (ite_eq_right e).trans ((hab (show y ∈ s.erase x from
          mem_erase.mpr ⟨e,hy⟩)).trans (ite_eq_right e).symm)
    have sg : Submodular G := by
      intro a b
      have hsup : off (a ⊔ b) = off a ⊔ off b := by
        funext y
        by_cases e : y = x <;> simp [off,e]
      have hinf : off (a ⊓ b) = off a ⊓ off b := by
        funext y
        by_cases e : y = x <;> simp [off,e]
      unfold G
      rw [hsup, hinf]
      exact hs _ _
    obtain ⟨K,hk,rk,le,eq⟩ := ih _ (erase_ssubset hx) G hg sg
    -- Charge the deleted vertex its last marginal on the full set.
    let topRow : V → Bool := fun _ => true
    let c := F topRow - G topRow
    let term (a : V → Bool) := if a x then c else 0
    refine ⟨K + term, ?_, ?_, ?_, ?_⟩
    · intro L M hm ho
      have eval (P : Law V) : P.integral term = P.oneMass x * c := by
        simp [integral, term, oneMass, sum_mul, ite_mul, mul_ite]
      rw [integral_add, integral_add, eval, eval, ho x hx,
        hk L M hm (fun y hy => ho y (mem_of_mem_erase hy))]
    · intro a b hab
      have sub : (↑(s.erase x) : Set V) ⊆ s := fun _ hy => mem_of_mem_erase hy
      simp only [Pi.add_apply, rk a b (hab.mono sub), term, hab hx]
    · intro a
      have marginal : G a + term a ≤ F a := by
        cases hax : a x
        · have e : off a = a := by
            funext y
            by_cases hy : y = x <;> simp [off,hy,hax]
          simp [term, hax, G, e]
        · have cup : a ⊔ off topRow = topRow := by
            funext y
            by_cases hy : y = x <;> simp [topRow,off,hy,hax]
          have cap : a ⊓ off topRow = off a := by
            funext y
            by_cases hy : y = x <;> simp [topRow,off,hy,hax]
          have step := hs a (off topRow)
          rw [cup, cap] at step
          simp only [term, hax, ↓reduceIte, c, G]
          linarith only [step]
      exact (add_le_add (le a) le_rfl).trans marginal
    · intro a ha
      have nest : Nested (s.erase x) u a := fun y hy z hz =>
        ha y (mem_of_mem_erase hy) z (mem_of_mem_erase hz)
      rw [Pi.add_apply, eq a nest]
      cases hax : a x
      · have e : off a = a := by
          funext y
          by_cases hy : y = x <;> simp [off,hy,hax]
        simp [term, hax, G, e]
      · -- Since x has minimum height, an upper set containing x is full.
        have full : Set.EqOn a topRow s := fun y hy => ha x hx y hy (hmin y hy) hax
        have full' : G a = G topRow := hg _ _ (full.mono fun _ hy => mem_of_mem_erase hy)
        simp [term, hax, c, full', hf _ _ full]

/-- Extend a pattern by zeros off the interface. -/
def fill (X : Set V) (b : X → Bool) (x : V) : Bool :=
  if hx : x ∈ X then b ⟨x,hx⟩ else false

/-- Filling a restriction gives back all the bits on the interface. -/
lemma fill_restrict (X : Set V) (a : V → Bool) :
    Set.EqOn (fill X (fun x => a x)) a X := fun x hx => by simp [fill,hx]

/-- Group the integral according to all patterns on the interface. -/
theorem integral_patterns [Fintype X] (L : Law V) {F : (V → Bool) → ℝ}
    (hf : Reads X F) : L.integral F =
    ∑ b : X → Bool, L.patternMass X (fill X b) * F (fill X b) := by
  simp only [integral, patternMass, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  let a : X → Bool := fun x => L.bit i x
  rw [sum_eq_single a]
  · have e := fill_restrict X (L.bit i)
    rw [ite_eq_left e.symm, hf _ _ e]
  · intro b _ ne
    have bad : ¬ Set.EqOn (L.bit i) (fill X b) X := by
      intro same
      apply ne
      funext x
      simpa [fill,a] using (same x.property).symm
    rw [ite_eq_right bad, zero_mul]
  · intro na
    exact (na (mem_univ _)).elim

/-- Equal modular data and rowwise comparison away from a height chain
give submodular comparison. Tied levels do not need a chosen order. -/
theorem below_of_patterns [Fintype V] (u : V → ℝ) (hm : L.mass = M.mass)
    (ho : ∀ x ∈ X, L.oneMass x = M.oneMass x)
    (compare : ∀ a, ¬ Nested X u a → L.patternMass X a ≤ M.patternMass X a) :
    L.Below M X := by
  intro F hf hs
  obtain ⟨K,hk,rk,le,eq⟩ := support u X.toFinset F (by simpa using hf) hs
  rw [Set.coe_toFinset] at hk rk eq
  let R := F - K
  have read : Reads X R := fun a b hab => congrArg₂ (· - ·) (hf a b hab) (rk a b hab)
  have hr : L.integral R ≤ M.integral R := by
    rw [L.integral_patterns read, M.integral_patterns read]
    apply sum_le_sum
    intro b _
    by_cases chain : Nested X u (fill X b)
    · simp [R, eq _ chain]
    · exact mul_le_mul_of_nonneg_right (compare _ chain) (sub_nonneg.mpr (le _))
  have e : F = R + K := (sub_add_cancel F K).symm
  rw [e, integral_add, integral_add, hk L M hm ho]
  exact add_le_add hr le_rfl

/-- A law carried by the height chain minimizes all submodular tests
among laws with its modular data. -/
theorem sweep_minimal [Fintype V] (u : V → ℝ) (hm : L.mass = M.mass)
    (ho : ∀ x ∈ X, L.oneMass x = M.oneMass x)
    (chain : ∀ i, 0 < L.w i → Nested X u (L.bit i)) : L.Below M X := by
  apply below_of_patterns u hm ho
  intro a bad
  have zero : L.patternMass X a = 0 := by
    apply sum_eq_zero
    intro i _
    split
    · rename_i same
      exact ((L.pos i).eq_or_lt.resolve_right fun hi => bad fun x hx y hy hxy => by
        rw [← same hx, ← same hy]
        exact chain i hi x hx y hy hxy).symm
    · rfl
  rw [zero]
  exact sum_nonneg fun i _ => by split; exact M.pos i; exact le_rfl

#print axioms ModularData
#print axioms support
#print axioms fill_restrict
#print axioms integral_patterns
#print axioms below_of_patterns
#print axioms sweep_minimal

end GNRS.Assembly.Law
