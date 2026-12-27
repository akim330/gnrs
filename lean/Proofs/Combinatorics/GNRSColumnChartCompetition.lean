import Proofs.Combinatorics.GNRSColumnSeparationNoise
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Option

/-!
# Comparing independently perturbed clipping branches

This proves the finite table comparison in the pinned interpolation.tex,
lines 378–453. Each input lists its local names and identifies the
coordinates it reads. Two different inputs can therefore be compared
using an atom's own coordinate in just one input. Within an interpolation
the comparison uses the later coordinate, since a descendant can read
the noise of an ancestor. The inherited chart needs no fresh coordinate.

The point type X may be the whole closed ball, with arbitrarily many
column representatives. The bound involves only the number of candidates.
-/

noncomputable section
open scoped Classical
namespace GNRS.Column.Competition
open Separation Finset

variable {I X W B : Type*} {x : X} {m : ℕ} {q η t : ℝ} {S T : Set I}

/-- A branch records both the numerical field and its chart identifier. -/
abbrev Field (I X W : Type*) (m : ℕ) := Noises I m → X → ℝ × W

/-- Directed variation from the center in raw field coordinates. -/
def Close (x : X) (t : ℝ) (F : Field I X W m) : Prop :=
  ∀ a y, |(F a y).1 - (F a x).1| ≤ t

/-- A candidate has a designated perturbation among the permitted slots.
Its intercept may depend on the values of other slots. -/
def Own (S : Set I) (q η : ℝ) (f : Noises I m → ℝ) : Prop :=
  ∃ i ∈ S, ∃ δ : ℝ, 0 < δ ∧ δ ≤ η ∧ q ≤ δ * m ∧
    ∀ a b, Off i a b → δ * (((a i).val : ℝ) - (b i).val) ≤ |f a - f b|

/-- A coordinate that the comparison branch does not read remains fresh
after subtraction of that branch. -/
lemma Own.sub {f g : Noises I m → ℝ} (own : Own S q η f)
    (indep : ∀ i ∈ S, ∀ a b, Off i a b → g a = g b) :
    Fresh q η (fun a => f a - g a) := by
  obtain ⟨i, hi, δ, hδ, mesh, width, gap⟩ := own
  refine ⟨i, δ, hδ, mesh, width, fun a b off => ?_⟩
  dsimp only
  rw [indep i hi a b off, sub_sub_sub_cancel_right]
  exact gap a b off

lemma Own.const {f : Noises I m → ℝ} (own : Own S q η f) (c : ℝ) :
    Fresh q η (fun a => c - f a) := by
  obtain ⟨i, _, δ, hδ, mesh, width, gap⟩ := own
  refine ⟨i, δ, hδ, mesh, width, fun a b off => ?_⟩
  rw [sub_sub_sub_cancel_left, abs_sub_comm]
  exact gap a b off

/-- A bounded deterministic list for one random branch or a combination
of random branches. The chart name attached to a candidate is fixed
across the ball, even when its actual intercept depends on the draw. -/
structure ListData (x : X) (q η t : ℝ) (S : Set I) (F : Field I X W m) where
  J : Type
  finite : Fintype J
  val : Noises I m → J → X → ℝ
  name : Noises I m → J → W
  cover : ∀ a y, ∃ i, F a y = (val a i y, name a i)
  candidate : ∀ a i y, |val a i y - val a i x| ≤ t
  variation : Close x t F
  own : ∀ j, Own S q η (fun a => val a j x)
  reads : ∀ j i, i ∉ S → ∀ a b, Off i a b → val a j x = val b j x
  distinct : ∀ i j, i ≠ j → Fresh q η (fun a => val a i x - val a j x)

attribute [instance] ListData.finite

namespace ListData
variable {F G : Field I X W m} (A : ListData x q η t S F) (D : ListData x q η t T G)

/-- Comparisons between different interpolation tables need no ordering
of their depths, only disjointness of the two supports. -/
lemma cross (disj : Disjoint S T) (i : A.J) (j : D.J) :
    Fresh q η (fun a => A.val a i x - D.val a j x) :=
  (A.own i).sub fun k hk => D.reads j k (Set.disjoint_left.mp disj hk)

/-- Combine two random inputs that use distinct parts of the product.
The chosen operation must be a nonexpansive selection on the inputs. -/
def combine (disj : Disjoint S T) (op : ℝ × W → ℝ × W → ℝ × W)
    (chooses : ∀ u v, op u v = u ∨ op u v = v)
    (control : ∀ u v z w, |(op u v).1 - (op z w).1| ≤ max |u.1 - z.1| |v.1 - w.1|) :
    ListData x q η t (S ∪ T) (fun a y => op (F a y) (G a y)) where
  J := A.J ⊕ D.J
  finite := inferInstance
  val a := Sum.elim (A.val a) (D.val a)
  name a := Sum.elim (A.name a) (D.name a)
  cover a y := by
    rcases chooses (F a y) (G a y) with h | h
    · obtain ⟨i, hi⟩ := A.cover a y
      exact ⟨.inl i, h.trans hi⟩
    · obtain ⟨i, hi⟩ := D.cover a y
      exact ⟨.inr i, h.trans hi⟩
  candidate := by
    rintro a (i | i) y
    · exact A.candidate a i y
    · exact D.candidate a i y
  variation a y := (control ..).trans (max_le (A.variation a y) (D.variation a y))
  own := by
    rintro (j | j)
    · obtain ⟨i, hi, rest⟩ := A.own j
      exact ⟨i, .inl hi, rest⟩
    · obtain ⟨i, hi, rest⟩ := D.own j
      exact ⟨i, .inr hi, rest⟩
  reads := by
    rintro (j | j) i hi
    · exact A.reads j i (fun h => hi (.inl h))
    · exact D.reads j i (fun h => hi (.inr h))
  distinct := by
    rintro (i | i) (j | j) ne
    · exact A.distinct i j (fun h => ne (congrArg Sum.inl h))
    · exact A.cross D disj i j
    · exact D.cross A disj.symm i j
    · exact D.distinct i j (fun h => ne (congrArg Sum.inr h))

end ListData

/-- Break ties in favor of the left input, in particular retaining the
inherited identifier when no proposal strictly improves the old field. -/
def lower (u v : ℝ × W) := if u.1 ≤ v.1 then u else v
def higher (u v : ℝ × W) := if v.1 ≤ u.1 then u else v

@[simp] lemma lower_val (u v : ℝ × W) : (lower u v).1 = min u.1 v.1 := by
  unfold lower
  split
  · exact (min_eq_left ‹_›).symm
  · exact (min_eq_right (le_of_not_ge ‹_›)).symm

@[simp] lemma higher_val (u v : ℝ × W) : (higher u v).1 = max u.1 v.1 := by
  unfold higher
  split
  · exact (max_eq_left ‹_›).symm
  · exact (max_eq_right (le_of_not_ge ‹_›)).symm

variable {F G : Field I X W m}

def ListData.lower (A : ListData x q η t S F) (D : ListData x q η t T G)
    (disj : Disjoint S T) :
    ListData x q η t (S ∪ T) (fun a y => Competition.lower (F a y) (G a y)) :=
  A.combine D disj Competition.lower (by intros; unfold Competition.lower; split <;> simp)
    (by intros; rw [lower_val, lower_val]; exact abs_min_sub_min_le_max ..)

def ListData.higher (A : ListData x q η t S F) (D : ListData x q η t T G)
    (disj : Disjoint S T) :
    ListData x q η t (S ∪ T) (fun a y => Competition.higher (F a y) (G a y)) :=
  A.combine D disj Competition.higher (by intros; unfold Competition.higher; split <;> simp)
    (by intros; rw [higher_val, higher_val]; exact abs_max_sub_max_le_max ..)

section Family
variable [Fintype I] [DecidableEq I] [Fintype B]
  {support : B → Set I} {input : B → Field I X W m}

/-- Comparison with the one old branch and an arbitrary finite family
of random branches. Any expression using minima and maxima is covered
by its selection and center variation bounds. Names can be reused
across inputs. A split of identifiers forces a split of candidate names. -/
theorem comparison (A : ∀ b, ListData x q η t (support b) (input b))
    (ind : ∀ b c, b ≠ c → Disjoint (support b) (support c))
    (old : X → ℝ) (tag : W) (oldVar : ∀ y, |old y - old x| ≤ t)
    (result : Field I X W m)
    (select : ∀ a y, result a y = (old y, tag) ∨ ∃ b, result a y = input b a y)
    (var : Close x t result) (ht : 0 ≤ t) (hq : 0 < q) (hη : 0 ≤ η) :
    mass uniform (fun a => ∃ y, (result a x).2 ≠ (result a y).2) ≤
      ((∑ b, Fintype.card (A b).J : ℕ) + 1 : ℝ)^2 * (4*t + η) / q := by
  let J := Option (Σ b, (A b).J)
  let V (a : Noises I m) : J → X → ℝ
    | none => old
    | some ⟨b, i⟩ => (A b).val a i
  let N (a : Noises I m) : J → W
    | none => tag
    | some ⟨b, i⟩ => (A b).name a i
  have cover (a : Noises I m) (y : X) : ∃ i, result a y = (V a i y, N a i) := by
    rcases select a y with h | ⟨b, h⟩
    · exact ⟨none, h⟩
    obtain ⟨i, hi⟩ := (A b).cover a y
    exact ⟨some ⟨b,i⟩, h.trans hi⟩
  choose win chosen using cover
  have fresh (i j : J) (ne : i ≠ j) : Fresh q η (fun a => V a i x - V a j x) := by
    rcases i with _ | ⟨b,i⟩ <;> rcases j with _ | ⟨c,j⟩
    · exact (ne rfl).elim
    · exact ((A c).own j).const (old x)
    · exact ((A b).own i).sub (g := fun _ => old x) (by intros; rfl)
    · by_cases eq : b = c
      · subst c
        exact (A b).distinct i j (fun h => ne (by rw [h]))
      exact (A b).cross (A c) (ind b c eq) i j
  have card : (Fintype.card J : ℝ) = (∑ b, Fintype.card (A b).J : ℕ) + (1 : ℝ) := by
    rw [Fintype.card_option, Fintype.card_sigma, Nat.cast_add, Nat.cast_one]
  rw [← card]
  apply split_probability V win x _ _ _ ht hq hη fresh
  · rintro a ⟨y, ne⟩
    refine ⟨y, fun h => ne ?_⟩
    rw [chosen a x, chosen a y, h]
  · rintro a (_ | ⟨b,i⟩) y
    · exact oldVar y
    · exact (A b).candidate a i y
  · intro a y
    have h := var a y
    rw [chosen a y, chosen a x] at h
    exact h

end Family

#print axioms Own.sub
#print axioms Own.const
#print axioms ListData.cross
#print axioms ListData.combine
#print axioms lower_val
#print axioms higher_val
#print axioms ListData.lower
#print axioms ListData.higher
#print axioms comparison
end GNRS.Column.Competition
