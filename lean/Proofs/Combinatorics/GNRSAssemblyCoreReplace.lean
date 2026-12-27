import Proofs.Combinatorics.GNRSAssemblyCoreProposal

/-!
# Passing the averaged proposal to the next table

At each outgoing adhesion separately, apply the short-list comparison
of §7 of `Papers/gnrs-article.tex` to the averaged fresh sweep. Assign
its two signs to the slots of the selected block. Pair cancellation
gives a legal list update. The submodular comparison applies on adding
back the unchanged slots. A child's list can consequently be chosen
before its new scalar, independently of the choices at other children.
-/

noncomputable section
namespace GNRS.Assembly.Core
open Finset
open scoped Classical

variable {V : Type*} [PseudoMetricSpace V] {k : ℕ} {X A : Set V} {S : Setup V k}

lemma slope_le (k : ℕ) : slope k ≤ 1 := by
  have h : (1 : ℝ) ≤ size k := by exact_mod_cast size_pos k
  exact (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
    (by linarith only [h] : (1:ℝ) ≤ 16 * (size k : ℝ))).trans_eq (by norm_num)

/-- The admissible perturbations are small enough for an update, and
normalization at the basepoint gives both the magnitude bound on the
update and the room for the two new sweeps. -/
lemma perturbation_bounds {e : V → ℝ} (he : Law.Perturbation (delta k) S.o e) :
    (∀ x y, |e x - e y| ≤ slope k * dist x y) ∧
    (∀ x, |e x| ≤ slope k * S.D) ∧ ∀ x, |e x| ≤ S.D := by
  have scale : 4 * delta k ≤ slope k := by
    unfold delta
    linarith only [slope_pos k]
  have inc (x y : V) : |e x - e y| ≤ slope k * dist x y :=
    (he.2 x y).trans (mul_le_mul_of_nonneg_right scale dist_nonneg)
  have bound (x : V) : |e x| ≤ slope k * S.D := by
    have h := inc x S.o
    rw [he.1, sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left (S.diam x S.o) (slope_pos k).le)
  exact ⟨inc,bound,fun x => (bound x).trans (mul_le_of_le_one_left S.dpos.le (slope_le k))⟩

namespace Block

variable (B : Block S X)

/-- A bijection from signed indices to the chosen slots. Only the
cardinality of the block matters. -/
private def allocate : (Fin (2^k) ⊕ Fin (2^k)) ≃ ↥B.U :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe, B.card, two_mul])

/-- Store plus and minus perturbations in the slots paired by
`allocate`, preserving each unselected entry verbatim. -/
def replacement (e : Fin (2^k) → V → ℝ) (i : Fin (size k)) : V → ℝ :=
  if hi : i ∈ B.U then
    B.m + Sum.elim e (-e) (B.allocate.symm ⟨i,hi⟩)
  else B.F i

/-- Reindexing the block works simultaneously for all tests of the
stored functions. The identities for values and sweeps both use this. -/
lemma sum_replacement (e : Fin (2^k) → V → ℝ) (H : (V → ℝ) → ℝ) :
    ∑ i ∈ B.U, H (B.replacement e i) =
      ∑ j, (H (B.m + e j) + H (B.m - e j)) := by
  let f (i : B.U) := H (B.replacement e i.val)
  have eval (j : Fin (2^k) ⊕ Fin (2^k)) :
      f (B.allocate j) = H (B.m + Sum.elim e (-e) j) := by
    unfold f replacement
    rw [dite_eq_left (B.allocate j).property]
    simp only [Subtype.coe_eta, Equiv.symm_apply_apply]
  rw [← sum_coe_sort B.U (fun i => H (B.replacement e i)), ← B.allocate.sum_comp f,
    Fintype.sum_sum_type, sum_add_distrib]
  simp only [eval, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, sub_eq_add_neg]

/-- The assigned perturbation of either sign still obeys the same
basepoint and slope bounds. -/
private lemma signed {e : Fin (2^k) → V → ℝ}
    (he : ∀ j, Law.Perturbation (delta k) S.o (e j)) {i : Fin (size k)} (hi : i ∈ B.U) :
    Law.Perturbation (delta k) S.o (B.replacement e i - B.m) := by
  rw [replacement, dite_eq_left hi, add_sub_cancel_left]
  cases B.allocate.symm ⟨i,hi⟩ with
  | inl j => exact he j
  | inr j =>
    change Law.Perturbation _ _ (-(e j))
    constructor
    · simp [(he j).1]
    · intro x y
      rw [Pi.neg_apply, Pi.neg_apply, neg_sub_neg, abs_sub_comm]
      exact (he j).2 x y

/-- All selected entries have changed together by one legal update.
The size bound is unchanged for future generations. -/
lemma history_replacement {e : Fin (2^k) → V → ℝ}
    (he : ∀ j, Law.Perturbation (delta k) S.o (e j)) :
    S.History (B.replacement e) := by
  apply B.hist.tail
  refine ⟨B.U,B.m,fun i hi => dite_eq_right hi,B.sum,?_,?_,?_⟩
  · intro x
    have sum := B.sum_replacement e (fun v => v x)
    have cancel (j : Fin (2^k)) : (B.m + e j) x + (B.m - e j) x = 2 * B.m x := by
      rw [Pi.add_apply, Pi.sub_apply]
      ring
    refine sum.trans ?_
    simp only [cancel, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      B.card, Nat.cast_mul, Nat.cast_ofNat]
    ring
  · exact fun i hi x => (perturbation_bounds (B.signed he hi)).2.1 x
  · exact fun i hi x y => (perturbation_bounds (B.signed he hi)).1 x y

/-- Reattaching the unselected sweeps recovers exactly the list
consumed at the child. -/
lemma table_replacement (e : Fin (2^k) → V → ℝ) (H : (V → Bool) → ℝ) :
    table S (B.replacement e) H = B.outside.integral H +
      (Law.pairSum (fun i => sweep S.M (B.u + e i))
        (fun i => sweep S.M (B.u - e i))).integral H := by
  rw [B.outside_eq, Law.pairSum_integral, table, ← sum_sdiff (subset_univ B.U)]
  congr 1
  · exact sum_congr rfl fun i hi => by
      rw [replacement, dite_eq_right (mem_sdiff.mp hi).2]
  · apply (B.sum_replacement e (fun v => (sweep S.M (S.h + v)).integral H)).trans
    exact sum_congr rfl fun i _ => by simp only [u, add_assoc, sub_eq_add_neg]

/-- The invariant to be passed to any one child with interface `A`.
The left side is a normalized law, so we compare `size k` copies of
it with the unnormalized sum of the new table. -/
def Dominates (S : Setup V k) (A : Set V) (F : Fin (size k) → V → ℝ) (L : Law V) : Prop :=
  ∀ H, Law.Reads A H → Law.Submodular H → (size k : ℝ) * L.integral H ≤ table S F H

variable [Fintype V]

/-- Apply the flatness comparison at an outgoing adhesion and perform
the identified block update. No conditional law needs to be sampled to
choose this new table. -/
theorem pass_table {Y : Draw V} (small : A.ncard ≤ k)
    (bound : ∀ i x, |Y.f i x| ≤ S.D) (center : ∀ x, Y.mean x = 0)
    (flat : (B.fresh Y).Flat A B.u (delta k)) :
    ∃ F, S.History F ∧ Dominates S A F (B.proposal Y).average := by
  obtain ⟨e,he,control⟩ := Law.compare_sweeps small S.o (delta_pos k).le
    (B.fresh_mass bound) (fun x _ => B.fresh_height bound center x) flat
  have mag (j) := (perturbation_bounds (he j)).2.2
  have plus (j) : (sweep S.M (B.u + e j)).Sweep S.M (B.u + e j) := B.new_sweep (mag j)
  have minus (j) : (sweep S.M (B.u - e j)).Sweep S.M (B.u - e j) := by
    rw [sub_eq_add_neg]
    apply B.new_sweep
    intro x
    simpa only [Pi.neg_apply, abs_neg] using mag j x
  have improved := control _ _ _ B.mean_sweep plus minus
  refine ⟨B.replacement e,B.history_replacement he,?_⟩
  intro H read submodular
  rw [B.average_eq, B.insert_eq, B.table_replacement]
  exact add_le_add le_rfl (improved H read submodular)

/-- At the child, any fresh perturbation vanishing on the adhesion
leaves the same trace. Thus the one table validated by `pass_table`
compares with every realization, as required by `Decomposition.pass`. -/
theorem accepts {Y : Draw V} (bound : ∀ i x, |Y.f i x| ≤ S.D)
    (zero : ∀ i, ∀ x ∈ X, Y.f i x = 0)
    {L : Law V} (prev : Dominates S X B.F L) :
    ∀ i, L.Below ((B.proposal Y).law i) X := by
  intro i H read hs
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (size_pos k) : (0:ℝ) < size k)
  exact (prev H read hs).trans_eq (B.incoming (bound i) (zero i) read).symm

#print axioms Core.slope_le
#print axioms Core.perturbation_bounds
#print axioms sum_replacement
#print axioms history_replacement
#print axioms table_replacement
#print axioms pass_table
#print axioms accepts

end Block
end GNRS.Assembly.Core
