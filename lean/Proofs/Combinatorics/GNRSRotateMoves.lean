import Proofs.Combinatorics.GNRSBendES
import Mathlib.Tactic.Ring

/-!
# Moving marked sites around a cycle in rounds

Unroll the cycle. The m marked sites become a strictly increasing
sequence P of natural numbers with P (i+m) = P i + n, and the targets
become such a sequence Q lying at or beyond P. In each round every site
moves forward as far as the previous position of the next site permits,
but never beyond its target. All sites move in the same round, along
disjoint arcs.

After k rounds the position of site i is the smaller of Q i and
P (i+k) - k. If n is at least 2m, then every m rounds gain at least
n/2 in the second term. Hence 8m rounds suffice for four full turns,
independently of n.
-/

namespace GNRS.Rotate

variable {m n i j k : ℕ} {P Q : ℕ → ℕ}

/-- The number of rounds that always suffices for m sites. -/
def rotateDepth (m : ℕ) : ℕ := 8*m

/-- The position of site i after k rounds. -/
def place (P Q : ℕ → ℕ) (k i : ℕ) : ℕ := min (Q i) (P (i+k) - k)

/-- An unrolled sequence of m marked sites on a cycle of length n. -/
structure Unrolled (m n : ℕ) (P : ℕ → ℕ) : Prop where
  mono : StrictMono P
  period : ∀ i, P (i+m) = P i + n

theorem Unrolled.le (p : Unrolled m n P) (i : ℕ) : i ≤ P i := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih => exact Nat.succ_le_of_lt (ih.trans_lt (p.mono (Nat.lt_succ_self i)))

theorem Unrolled.turns (p : Unrolled m n P) (i t : ℕ) : P (i+m*t) = P i + n*t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.mul_succ,← Nat.add_assoc,p.period,ih,Nat.mul_succ]
    omega

theorem place_zero (le : ∀ i, P i ≤ Q i) (i : ℕ) : place P Q 0 i = P i := by
  simpa [place] using le i

/-- The sites remain in the same strict order after every round. -/
theorem place_mono (p : Unrolled m n P) (q : Unrolled m n Q) (k : ℕ) :
    StrictMono (place P Q k) := by
  apply strictMono_nat_of_lt_succ
  intro i
  have a := q.mono (Nat.lt_succ_self i)
  have b := p.mono (show i+k < i+1+k by omega)
  have c := p.le (i+k)
  change min _ _ < min _ _
  simp only [Nat.succ_eq_add_one] at a
  omega

/-- No site ever moves backward. -/
theorem place_step (p : Unrolled m n P) (k i : ℕ) : place P Q k i ≤ place P Q (k+1) i := by
  have b := p.mono (show i+k < i+(k+1) by omega)
  unfold place
  omega

/-- A site stays strictly before the old position of its successor. -/
theorem place_free (p : Unrolled m n P) (q : Unrolled m n Q) (k i : ℕ) :
    place P Q (k+1) i < place P Q k (i+1) := by
  have a := q.mono (Nat.lt_succ_self i)
  have c := p.le (i+(k+1))
  have e : i+1+k = i+(k+1) := by omega
  unfold place
  rw [e]
  simp only [Nat.succ_eq_add_one] at a
  omega

theorem place_period (p : Unrolled m n P) (q : Unrolled m n Q) (k i : ℕ) :
    place P Q k (i+m) = place P Q k i + n := by
  have c := p.le (i+k)
  have e : i+m+k = i+k+m := by omega
  unfold place
  rw [e,p.period,q.period]
  omega

/-- All the sites have arrived after the stated number of rounds. -/
theorem place_end (p : Unrolled m n P) (room : 2*m ≤ n) (near : Q i ≤ P i + 4*n)
    (long : rotateDepth m ≤ k) : place P Q k i = Q i := by
  unfold rotateDepth at long
  -- Compare first at exactly 8m rounds, then use monotonicity.
  have a := p.turns i 8
  have le (s : ℕ) : P (i+8*m) + s ≤ P (i+8*m+s) := by
    induction s with
    | zero => simp
    | succ s ih =>
      have := p.mono (show i+8*m+s < i+8*m+(s+1) by omega)
      omega
  have b := le (k-8*m)
  rw [show i+8*m+(k-8*m) = i+k by omega] at b
  rw [show m*8 = 8*m by omega] at a
  unfold place
  omega

/-- Two different sites use disjoint arcs of the cycle in every round. -/
theorem place_apart (p : Unrolled m n P) (q : Unrolled m n Q) (k : ℕ)
    (ij : i < j) (jm : j < m) :
    place P Q (k+1) i < place P Q k j ∧ place P Q (k+1) j < place P Q k i + n := by
  have s := place_mono p q k
  refine ⟨(place_free p q k i).trans_le (s.monotone ij),?_⟩
  rw [← place_period p q]
  exact (place_free p q k j).trans_le (s.monotone (by omega))

/-- Unroll the marked sites from a cut at u, c full turns ahead. -/
def unroll {n : ℕ} (c : ℕ) (u : Fin n) (x : Fin m → Fin n) (i : ℕ) : ℕ :=
  if h : 0 < m then Bend.clock u (x ⟨i%m,Nat.mod_lt _ h⟩) + n*(i/m+c) else i

theorem clock_bounds {n : ℕ} (u x : Fin n) :
    u.val ≤ Bend.clock u x ∧ Bend.clock u x < u.val+n := by
  unfold Bend.clock
  split <;> omega

theorem unroll_at {n : ℕ} (c : ℕ) (u : Fin n) (x : Fin m → Fin n) (i : Fin m) :
    unroll c u x i.val = Bend.clock u (x i) + n*c := by
  have h := i.isLt
  simp [unroll,Nat.zero_lt_of_lt h,Nat.mod_eq_of_lt h,Nat.div_eq_of_lt h]

theorem unrolled {n : ℕ} (pos : 0 < m) (c : ℕ) (u : Fin n) (x : Fin m → Fin n)
    (s : StrictMono (Bend.clock u ∘ x)) : Unrolled m n (unroll c u x) := by
  refine ⟨strictMono_nat_of_lt_succ fun i => ?_,fun i => ?_⟩
  · simp only [unroll,pos,↓reduceDIte]
    have low := Nat.mod_lt i pos
    have split := Nat.div_add_mod i m
    by_cases last : i%m+1 = m
    · -- The successor of the last site is the first one a full turn later.
      have e : i+1 = m*(i/m+1) := by rw [Nat.mul_succ]; omega
      have d : (i+1)/m = i/m+1 := by rw [e,Nat.mul_div_cancel_left _ pos]
      rw [d]
      have a := clock_bounds u (x ⟨i%m,Nat.mod_lt _ pos⟩)
      have b := clock_bounds u (x ⟨(i+1)%m,Nat.mod_lt _ pos⟩)
      have f : n*(i/m+1+c) = n*(i/m+c)+n := by ring
      omega
    have lt : i%m+1 < m := by omega
    have e : i+1 = i%m+1+m*(i/m) := by omega
    have d : (i+1)/m = i/m := by
      rw [e,Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt lt,Nat.zero_add]
    have r : (i+1)%m = i%m+1 := by
      rw [e,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lt]
    rw [d]
    have a := @s ⟨i%m,low⟩ ⟨(i+1)%m,Nat.mod_lt _ pos⟩ (by simp only [Fin.mk_lt_mk]; omega)
    exact Nat.add_lt_add_right a _
  simp only [unroll,pos,↓reduceDIte,Nat.add_mod_right,Nat.add_div_right _ pos]
  ring

/-- With the targets two turns ahead of the sites, the targets lie at or
beyond the sites and within four turns of them. -/
theorem unroll_near {n : ℕ} (u v : Fin n) (x y : Fin m → Fin n) (i : ℕ) :
    unroll 0 u x i ≤ unroll 2 v y i ∧ unroll 2 v y i ≤ unroll 0 u x i + 4*n := by
  unfold unroll
  split
  next pos =>
    have a := clock_bounds u (x ⟨i%m,Nat.mod_lt _ pos⟩)
    have b := clock_bounds v (y ⟨i%m,Nat.mod_lt _ pos⟩)
    have f : n*(i/m+2) = n*(i/m+0)+2*n := by ring
    omega
  next => omega

#print axioms Unrolled.le
#print axioms Unrolled.turns
#print axioms place_zero
#print axioms place_mono
#print axioms place_step
#print axioms place_free
#print axioms place_period
#print axioms place_end
#print axioms place_apart
#print axioms clock_bounds
#print axioms unroll_at
#print axioms unrolled
#print axioms unroll_near

end GNRS.Rotate
