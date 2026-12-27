import Proofs.Combinatorics.GNRSColumnChartCandidates

/-!
# Clipping proposals with spatial domains

For a kept proposal that is available somewhere but not everywhere on
the test ball, it suffices to show that it never improves the old
field there. We can then ignore that proposal in the list of possible
winners. This avoids paying a probability for each crossed cell.
Only proposals defined on the whole ball enter the candidate count.
-/

noncomputable section
open scoped Classical
namespace GNRS.Column.Competition
open Finset Separation

variable {I X W B : Type*} {m N P : ℕ} {q η t : ℝ} {x : X}

/-- The envelope includes the old branch. In case of a tie with that
branch the identifier must be inherited. Other ties are arbitrary. -/
structure Maximum (old : ℝ × W) (allowed : B → Prop) (F : B → ℝ × W) (out : ℝ × W) : Prop where
  base : old.1 ≤ out.1
  top : ∀ b, allowed b → (F b).1 ≤ out.1
  wins : out = old ∨ ∃ b, allowed b ∧ old.1 < (F b).1 ∧ out = F b

/-- Finite maximum with a consistent choice, including empty domains. -/
theorem exists_maximum [Fintype B] (old : ℝ × W) (allowed : B → Prop) (F : B → ℝ × W) :
    ∃ out, Maximum old allowed F out := by
  by_cases h : ∃ b, allowed b ∧ old.1 < (F b).1
  · obtain ⟨b, hb, improve⟩ := h
    let use := univ.filter allowed
    have mem (j : B) (hj : allowed j) : j ∈ use := mem_filter.mpr ⟨mem_univ _, hj⟩
    obtain ⟨i, hi, top⟩ := exists_max_image use (fun j => (F j).1) ⟨b, mem b hb⟩
    have lt := improve.trans_le (top b (mem b hb))
    exact ⟨F i, lt.le, fun j hj => top j (mem j hj), .inr ⟨i,(mem_filter.mp hi).2,lt,rfl⟩⟩
  exact ⟨old,le_rfl,fun j hj => le_of_not_gt (fun lt => h ⟨j,hj,lt⟩), .inl rfl⟩

def peak [Fintype B] (old : ℝ × W) (allowed : B → Prop) (F : B → ℝ × W) : ℝ × W :=
  (exists_maximum old allowed F).choose

lemma peak_spec [Fintype B] (old : ℝ × W) (allowed : B → Prop) (F : B → ℝ × W) :
    Maximum old allowed F (peak old allowed F) :=
  (exists_maximum old allowed F).choose_spec

variable {dom : B → X → Prop} {input : B → Field I X W m}
  {old : X → ℝ} {tag : W} {out : Field I X W m} {support : B → Set I}

/-- Domains fully covering the test ball. This index type is determined
before the current branch noises are sampled. -/
abbrev Full (dom : B → X → Prop) := {b : B // ∀ y, dom b y}

/-- Every proposal cut off by a domain boundary on the ball is inactive
throughout its part of the ball. -/
def Inactive (dom : B → X → Prop) (input : B → Field I X W m) (old : X → ℝ) :=
  ∀ b y, dom b y → (∃ z, ¬ dom b z) → ∀ a, (input b a y).1 ≤ old y

/-- Even a very large number of discarded domains cannot change the
result. The old branch is a possible winner everywhere. -/
lemma selected (h : ∀ a y, Maximum (old y, tag) (fun b => dom b y)
    (fun b => input b a y) (out a y)) (off : Inactive dom input old) (a : Noises I m) (y : X) :
    out a y = (old y, tag) ∨ ∃ b : Full dom, out a y = input b.1 a y := by
  rcases (h a y).wins with keep | ⟨b,hb,lt,win⟩
  · exact .inl keep
  have full (z : X) : dom b z := by
    by_contra bad
    exact lt.not_ge (off b y hb ⟨z,bad⟩ a)
  exact .inr ⟨⟨b,full⟩,win⟩

/-- The finite maximum inherits a uniform center variation bound from
the old field and the full proposals, with no factor for their number. -/
lemma peak_close (h : ∀ a y, Maximum (old y, tag) (fun b => dom b y)
    (fun b => input b a y) (out a y)) (off : Inactive dom input old)
    (oldVar : ∀ y, |old y - old x| ≤ t)
    (var : ∀ b : Full dom, Close x t (input b.1)) : Close x t out := by
  intro a y
  rw [abs_le]
  constructor
  · rcases selected h off a x with base | ⟨b,win⟩
    · rw [base]
      have hy : old y ≤ (out a y).1 := (h a y).base
      dsimp only
      linarith only [hy,(abs_le.mp (oldVar y)).1]
    · rw [win]
      have hy : (input b.1 a y).1 ≤ (out a y).1 := (h a y).top _ (b.2 y)
      linarith only [hy,(abs_le.mp (var b a y)).1]
  · rcases selected h off a y with base | ⟨b,win⟩
    · rw [base]
      have hx : old x ≤ (out a x).1 := (h a x).base
      dsimp only
      linarith only [hx,(abs_le.mp (oldVar y)).2]
    · rw [win]
      have hx : (input b.1 a x).1 ≤ (out a x).1 := (h a x).top _ (b.2 x)
      linarith only [hx,(abs_le.mp (var b a y)).2]

/-- The conditional probability for all identifiers on the ball.
P bounds the number of surviving groups and N bounds the number
of random candidate names in each. The extra name is the old branch. -/
theorem persist [Fintype I] [DecidableEq I] [Fintype (Full dom)]
    (h : ∀ a y, Maximum (old y, tag) (fun b => dom b y) (fun b => input b a y) (out a y))
    (off : Inactive dom input old) (oldVar : ∀ y, |old y - old x| ≤ t)
    (ind : ∀ b c : Full dom, b ≠ c → Disjoint (support b.1) (support c.1))
    (listed : ∀ b : Full dom, Listed x q η t (support b.1) (input b.1) N)
    (pack : Fintype.card (Full dom) ≤ P) (ht : 0 ≤ t) (hq : 0 < q) (hη : 0 ≤ η) :
    mass uniform (fun a => ∃ y, (out a x).2 ≠ (out a y).2) ≤
      ((P : ℝ) * N + 1)^2 * (4*t + η) / q := by
  choose A size using listed
  have vary := peak_close h off oldVar (fun b => (A b).variation)
  have number : (∑ b, Fintype.card (A b).J) ≤ P * N := by
    refine (sum_le_sum (s := univ) (fun i _ => size i)).trans ?_
    rw [sum_const, card_univ, smul_eq_mul]
    exact Nat.mul_le_mul_right _ pack
  refine (comparison (input := fun b : Full dom => input b.1)
    (support := fun b : Full dom => support b.1) A ind old tag oldVar out
    (selected h off) vary ht hq hη).trans ?_
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) hq.le
  apply pow_le_pow_left₀ (by positivity)
  exact add_le_add_left (by exact_mod_cast number) _

#print axioms exists_maximum
#print axioms peak_spec
#print axioms selected
#print axioms peak_close
#print axioms persist
end GNRS.Column.Competition
