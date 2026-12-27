import Proofs.Combinatorics.GNRSChordTarget

/-!
# Reversing a cyclic interval of the rim

In the unwrapped coordinates based at o the second interval is
[clock o c, n + o.val). Reflect this interval and leave the first
one fixed. For arbitrary permutations satisfying the flip interface,
we also check preservation of the bank partition and reversal of
strict order in the second interval, in both directions.
-/

namespace GNRS.Chord
open Bend

variable {n : ℕ} {o c x y : Fin n} {σ : Equiv.Perm (Fin n)}

/-- Clock coordinates visit every integer in one period, including
those beyond the end of the original linear order. -/
private lemma in_period (o x : Fin n) : o.val ≤ clock o x ∧ clock o x < n + o.val := by
  unfold clock
  split <;> omega

private lemma place (o : Fin n) {t : ℕ} (lo : o.val ≤ t) (hi : t < n + o.val) :
    ∃ x, clock o x = t := by
  by_cases h : t < n
  · exact ⟨⟨t,h⟩,ite_eq_left (show o ≤ (⟨t,h⟩ : Fin n) from lo)⟩
  let x : Fin n := ⟨t-n,by omega⟩
  have e : x < o := show t-n < o.val by omega
  refine ⟨x,?_⟩
  rw [clock,ite_eq_right e.not_ge]
  change n+(t-n) = t
  omega

/-- Every pair of cuts admits a bank flip. This includes c = o,
which leaves the first bank empty and reflects the entire rim. -/
theorem exists_flip (o c : Fin n) : ∃ σ, Bend.BankFlip o c σ := by
  let a := clock o c
  let b := n + o.val - 1
  let reflect (t : ℕ) := if t < a then t else a + (b - t)
  have low : o.val ≤ a := (in_period o c).1
  have realize (x : Fin n) : ∃ y, clock o y = reflect (clock o x) := by
    have valid := in_period o x
    apply place
    · unfold reflect
      split <;> omega
    · unfold reflect b
      split <;> omega
  choose s eq using realize
  have inv : Function.Involutive s := by
    intro x
    apply clock_injective o
    rw [eq,eq]
    have valid := in_period o x
    unfold reflect b
    split_ifs <;> omega
  refine ⟨⟨s,s,inv,inv⟩,?_,?_,?_⟩
  · intro x h
    exact clock_injective o ((eq x).trans (ite_eq_left h))
  · intro x h
    change a ≤ clock o (s x)
    rw [eq,show reflect (clock o x) = a + (b - clock o x) from ite_eq_right h.not_gt]
    omega
  · intro x y hx hy
    change clock o (s y) < clock o (s x)
    rw [eq,eq]
    have valid := in_period o y
    unfold reflect a b
    split_ifs <;> omega

namespace Flip
variable (F : BankFlip o c σ)

include F

lemma same_bank (x : Fin n) : clock o (σ x) < clock o c ↔ clock o x < clock o c := by
  constructor
  · exact fun h => lt_of_not_ge fun k => h.not_ge (F.stays _ k)
  · exact fun h => (congrArg (clock o) (F.fixed _ h)).trans_lt h

/-- The inverse is fixed on each point of the first interval. -/
lemma fixed (h : clock o x < clock o c) : σ.symm x = x :=
  σ.injective ((σ.apply_symm_apply x).trans (F.fixed _ h).symm)

lemma stays (h : clock o c ≤ clock o x) : clock o c ≤ clock o (σ.symm x) := by
  have e := same_bank F (σ.symm x)
  rw [σ.apply_symm_apply] at e
  exact le_of_not_gt (e.not.mp h.not_gt)

/-- On second-bank points the inverse reverses strict comparison
in both directions. -/
lemma reverse (hx : clock o c ≤ clock o x) (hy : clock o c ≤ clock o y) :
    clock o (σ.symm y) < clock o (σ.symm x) ↔ clock o x < clock o y := by
  constructor
  · intro h
    simpa only [σ.apply_symm_apply] using F.reverse _ _ (stays F hy) h
  · intro h
    rcases lt_trichotomy (clock o (σ.symm y)) (clock o (σ.symm x)) with lt | eq | gt
    · exact lt
    · have e := σ.symm.injective (clock_injective o eq)
      exact (h.ne (congrArg (clock o) e.symm)).elim
    · have r := F.reverse _ _ (stays F hx) gt
      rw [σ.apply_symm_apply,σ.apply_symm_apply] at r
      exact (h.not_gt r).elim

/-- Transporting every endpoint preserves the transaction at the
same cuts, even though the point c itself can move. -/
lemma banks {P : Family n} (B : Banks P o c) :
    Banks (P.image fun p => p.image σ) o c := by
  intro p hp a ha b hb ne
  obtain ⟨p,hpp,rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨a,haa,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨b,hbb,rfl⟩ := Finset.mem_image.mp hb
  rw [split_clock,same_bank F,same_bank F]
  exact split_clock.mp (B p hpp a haa b hbb (fun e => ne (congrArg σ e)))

end Flip

#print axioms in_period
#print axioms place
#print axioms exists_flip
#print axioms Flip.same_bank
#print axioms Flip.fixed
#print axioms Flip.stays
#print axioms Flip.reverse
#print axioms Flip.banks

end GNRS.Chord
