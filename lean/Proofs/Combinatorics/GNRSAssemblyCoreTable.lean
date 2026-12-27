import Proofs.Combinatorics.GNRSAssemblyCoreScalar
import Proofs.Combinatorics.GNRSAssemblyCoreSlots
import Proofs.Combinatorics.GNRSAssemblyList

/-!
# Choosing and bounding the block of slots at a core

In §7 of `Papers/gnrs-article.tex` the input to a piece includes a
table of perturbations on the whole vertex set. Pick a compatible
block of `2 * 2^k` entries. Its mean has the same size and Lipschitz
bounds as the individual entries, uniformly in the depth. This file
also records the cancellation for any affine expression in either
the entries or their increments, used for heights and edge upper bounds.
-/

noncomputable section
namespace GNRS.Assembly.Core
open Finset Relation

variable {V : Type*} [PseudoMetricSpace V] {k : ℕ} {X : Set V}

/-- Data shared across all branches. The diameter bound `D` controls
magnitudes, while the arbitrary cutoff `M` also allows for translating
the prescribed height. Only `k` enters the slot counts and slopes. -/
structure Setup (V : Type*) [PseudoMetricSpace V] (k : ℕ) where
  h : V → ℝ
  o : V
  D : ℝ
  M : ℝ
  dpos : 0 < D
  diam : ∀ x y : V, dist x y ≤ D
  lip : ∀ x y, |h x - h y| ≤ dist x y
  cutoff : ∀ x, |h x| + 2 * D ≤ M

namespace Setup
variable (S : Setup V k)

/-- Every history starts at the all-zero list. Each new perturbation
relative to the chosen average has slope at most `slope k` and vanishes
at `o`, so its magnitude is at most `slope k * D`. -/
def History (F : Fin (size k) → V → ℝ) : Prop :=
  ReflTransGen (Slots.Update (slope k) (slope k * S.D)) 0 F

lemma cutoff_nonneg : 0 ≤ S.M := by
  linarith only [S.cutoff S.o, abs_nonneg (S.h S.o), S.dpos]

lemma slope_bound (k : ℕ) : ((size k : ℝ) - 1) * slope k ≤ 1/16 := by
  have hk := size_pos k
  unfold slope
  rw [← mul_div_assoc, mul_one]
  apply (div_le_iff₀ (by positivity : 0 < 16 * (size k : ℝ))).mpr
  linarith

variable {S} {F : Fin (size k) → V → ℝ}

lemma History.zero (hist : S.History F) (x : V) : ∑ i, F i x = 0 :=
  (Slots.list_bound (slope_pos k).le (mul_nonneg (slope_pos k).le S.dpos.le) hist).1 x

lemma History.bound (hist : S.History F) (i : Fin (size k)) (x : V) :
    |F i x| ≤ S.D := by
  have h := (Slots.list_bound (slope_pos k).le
    (mul_nonneg (slope_pos k).le S.dpos.le) hist).2.1 i x
  rw [Fintype.card_fin, ← mul_assoc] at h
  exact h.trans (mul_le_of_le_one_left S.dpos.le ((slope_bound k).trans (by norm_num)))

lemma History.increment (hist : S.History F) (i : Fin (size k)) (x y : V) :
    |F i x - F i y| ≤ dist x y / 16 := by
  have h := (Slots.list_bound (slope_pos k).le
    (mul_nonneg (slope_pos k).le S.dpos.le) hist).2.2 i x y
  rw [Fintype.card_fin] at h
  exact h.trans ((mul_le_mul_of_nonneg_right (slope_bound k) dist_nonneg).trans_eq (by ring))

lemma History.room (hist : S.History F) (i : Fin (size k)) (x : V) :
    |(S.h + F i) x| ≤ S.M := by
  refine (abs_add_le _ _).trans ?_
  linarith only [S.cutoff x, hist.bound i x, S.dpos]

end Setup

/-- A block selected using the incoming table, before drawing a fresh
scalar at this bag. The coordinate `m` is the mean perturbation, and
`h + m` is the mean height. -/
structure Block (S : Setup V k) (X : Set V) where
  F : Fin (size k) → V → ℝ
  hist : S.History F
  U : Finset (Fin (size k))
  card : U.card = 2 * 2^k
  order : ∀ i ∈ U, ∀ j ∈ U, ∀ x ∈ X, ∀ y ∈ X,
    (S.h + F i) x < (S.h + F i) y → (S.h + F j) x ≤ (S.h + F j) y
  m : V → ℝ
  sum : ∀ x, (∑ i ∈ U, F i x) = U.card * m x

namespace Block
variable {S : Setup V k}

/-- The pigeonhole bound for one order works for every reachable
table, including the initial table at an empty root input. -/
theorem select [Fintype V] (small : X.ncard ≤ k) {F : Fin (size k) → V → ℝ}
    (hist : S.History F) : ∃ B : Block S X, B.F = F := by
  have many : (Nat.factorial k) ^ Fintype.card Unit * (2 * 2^k - 1) <
      (univ : Finset (Fin (size k))).card := by
    rw [card_univ,Fintype.card_fin]
    simp [size]
  obtain ⟨U,_,card,ord⟩ := Law.select_slots (n := 2 * 2^k) small univ many
    (fun i _ => S.h + F i)
  have pos : 0 < U.card := card.symm ▸ (by positivity : 0 < 2 * 2^k)
  let m (x : V) := (∑ i ∈ U, F i x) / U.card
  have avg (x : V) : (∑ i ∈ U, F i x) = U.card * m x :=
    (mul_div_cancel₀ _ (by positivity : (U.card : ℝ) ≠ 0)).symm
  exact ⟨⟨F,hist,U,card,fun i hi j hj => ord i hi j hj (),m,avg⟩,rfl⟩

variable (B : Block S X)

/-- The unperturbed scalar at this bag. -/
def u : V → ℝ := S.h + B.m

lemma card_pos : 0 < (B.U.card : ℝ) := by rw [B.card]; positivity

lemma mean (x : V) : ∑ i ∈ B.U, (S.h + B.F i) x = B.U.card * B.u x := by
  simp only [Pi.add_apply, sum_add_distrib, sum_const, nsmul_eq_mul, B.sum, u, mul_add]

private lemma bound_mean {f : Fin (size k) → ℝ} {m R : ℝ}
    (sum : (∑ i ∈ B.U, f i) = B.U.card * m) (bound : ∀ i, |f i| ≤ R) :
    |m| ≤ R := by
  apply le_of_mul_le_mul_left _ B.card_pos
  rw [← abs_of_pos B.card_pos, ← abs_mul, abs_of_pos B.card_pos, ← sum]
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => bound i).trans_eq
    (by rw [sum_const,nsmul_eq_mul]))

lemma magnitude (x : V) : |B.m x| ≤ S.D :=
  B.bound_mean (B.sum x) (fun i => B.hist.bound i x)

lemma increment (x y : V) : |B.m x - B.m y| ≤ dist x y / 16 := by
  apply B.bound_mean (f := fun i => B.F i x - B.F i y) _ (fun i => B.hist.increment i x y)
  rw [sum_sub_distrib, B.sum, B.sum, mul_sub]

/-- The scalar handed to the core satisfies the required slope bound. -/
lemma lip (x y : V) : |B.u x - B.u y| ≤ 2 * dist x y := by
  rw [u, Pi.add_apply, Pi.add_apply, add_sub_add_comm]
  apply (abs_add_le _ _).trans
  linarith only [S.lip x y, B.increment x y, dist_nonneg (x := x) (y := y)]

/-- The cutoff still accommodates the entire fresh perturbation. -/
lemma room (x : V) : |B.u x| + S.D ≤ S.M := by
  have hu : |B.u x| ≤ |S.h x| + |B.m x| := abs_add_le _ _
  linarith only [hu, B.magnitude x, S.cutoff x]

/-- The affine sum after replacing the selected slots by their mean
equals the full sum. The total perturbation vanishes by the list bound. -/
lemma affine {g : Fin (size k) → ℝ} {b : ℝ} (base slope : ℝ)
    (total : ∑ i, g i = 0) (selected : ∑ i ∈ B.U, g i = B.U.card * b) :
    (∑ i ∈ univ \ B.U, (base + slope * g i)) + B.U.card * (base + slope * b) =
      (size k : ℝ) * base := by
  have group : (∑ i ∈ B.U, (base + slope * g i)) = B.U.card * (base + slope * b) := by
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,selected]
    ring
  rw [← group, sum_sdiff (subset_univ _), sum_add_distrib, sum_const,
    nsmul_eq_mul, card_univ, Fintype.card_fin, ← mul_sum, total, mul_zero, add_zero]

#print axioms Setup.cutoff_nonneg
#print axioms Setup.slope_bound
#print axioms Setup.History.zero
#print axioms Setup.History.bound
#print axioms Setup.History.increment
#print axioms Setup.History.room
#print axioms select
#print axioms card_pos
#print axioms mean
#print axioms magnitude
#print axioms increment
#print axioms lip
#print axioms room
#print axioms affine
end Block
end GNRS.Assembly.Core
