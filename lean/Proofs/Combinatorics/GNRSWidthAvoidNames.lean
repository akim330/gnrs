import Proofs.Combinatorics.GNRSWidthAvoidBatch
import Proofs.Combinatorics.GNRSWidthAvoidPair

/-!
# Names and launches in the common-bag schedule

Use one geometric name per dyadic exponent and one for the temporary
comparison. At an input, protect exactly the active names. Every name
is either launched there or has the same run start as the corresponding
name at the parent.
-/

noncomputable section
open scoped Classical
namespace GNRS.Width.Avoid
open Finset Assembly Runs SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {n R : ℕ}
  {T : Decomposition G n} {d : V → V → ℝ} {active : Fin (n+1) → Finset ℤ}
  {i : Fin (n+1)} {e : Option ℤ}

/-- Temporary plus one name per active scale. -/
def names (L : Finset ℤ) : Finset (Option ℤ) := insert none (L.image some)

theorem names_card {L : Finset ℤ} (small : L.card ≤ R) : (names L).card ≤ R + 1 :=
  (card_insert_le _ _).trans (Nat.add_le_add_right (card_image_le.trans small) _)

theorem mem_names {L : Finset ℤ} : e ∈ names L ↔ ∀ z, e = some z → z ∈ L := by
  cases e <;> simp [names]

/-- The temporary name starts at the current bag by definition. -/
def source (T : Decomposition G n) (d : V → V → ℝ)
    (i : Fin (n+1)) (e : Option ℤ) : Fin (n+1) :=
  e.elim i (fun z => T.runStart d (2^z) i)

/-- New launches, all made on copies of this same station. -/
def starts (T : Decomposition G n) (d : V → V → ℝ) (i : Fin (n+1)) (L : Finset ℤ) :=
  (names L).filter (fun e => source T d i e = i)

theorem starts_sub (T : Decomposition G n) (d : V → V → ℝ) (i : Fin (n+1)) (L : Finset ℤ) :
    starts T d i L ⊆ names L := filter_subset _ _

theorem continuing (spec : ∀ i z, z ∈ active i ↔ Active d (T.input i) (2^z))
    (live : e ∈ names (active i)) (old : e ∉ starts T d i (active i)) :
    i ≠ 0 ∧ e ∈ names (active (T.parent i)) ∧
      source T d i e = source T d (T.parent i) e := by
  have diff : source T d i e ≠ i := fun eq => old (mem_filter.mpr ⟨live,eq⟩)
  cases e with
  | none => exact (diff rfl).elim
  | some z =>
    have now := (spec i z).mp (mem_names.mp live z rfl)
    have ne : i ≠ 0 := by
      rintro rfl
      simp [Active, Decomposition.input] at now
    have prev : Active d (T.input (T.parent i)) (2^z) := by
      by_contra off
      apply diff
      change T.runStart d _ i = i
      rw [Decomposition.runStart,dite_eq_right ne,ite_eq_right off]
    refine ⟨ne, mem_names.mpr ?_, T.runStart_parent ne prev⟩
    intro z' eq
    rw [← Option.some.inj eq]
    exact (spec _ _).mpr prev

#print axioms names_card
#print axioms mem_names
#print axioms starts_sub
#print axioms continuing

end GNRS.Width.Avoid
