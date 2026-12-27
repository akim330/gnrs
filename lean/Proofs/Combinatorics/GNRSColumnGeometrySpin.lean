import Proofs.Combinatorics.GNRSColumnGeometryRotation

/-!
# Comparing consecutive blocks in a local rotation

For a block of incidences the sum of a flow on it is its total
outward flux. When two blocks are consecutive, their contribution
to the alternating form depends only on the two total fluxes.
For balanced rows, a block placed before all others contributes
nothing against its complement. These identities are used for both
joining pieces and reversing a contraction.
-/

noncomputable section
open scoped Classical
namespace GNRS.Column.Spin

variable {V : Type*} [Fintype V] {r s : V → ℕ} {A B : Set V} {c d : V → ℤ}

/-- Restrict a row of the flow to a specified block. -/
def keep (A : Set V) (c : V → ℤ) (i : V) := if i ∈ A then c i else 0

omit [Fintype V] in
lemma keep_in {i : V} (h : i ∈ A) (c : V → ℤ) : keep A c i = c i := ite_eq_left h

omit [Fintype V] in
lemma keep_out {i : V} (h : i ∉ A) (c : V → ℤ) : keep A c i = 0 := ite_eq_right h

omit [Fintype V] in
lemma keep_ne {i : V} (ne : keep A c i ≠ 0) : i ∈ A ∧ c i ≠ 0 := by
  have hi : i ∈ A := by_contra fun hn => ne (keep_out hn c)
  exact ⟨hi, by rwa [keep_in hi] at ne⟩

omit [Fintype V] in
lemma keep_split (A : Set V) (c : V → ℤ) : c = keep A c + keep Aᶜ c := by
  ext i
  by_cases h : i ∈ A <;> simp [keep,h]

/-- Total flow on a block, including its sign. -/
def mass (c : V → ℤ) := ∑ i, c i

lemma mass_add (c d : V → ℤ) : mass (c+d) = mass c + mass d := by
  simp [mass, Finset.sum_add_distrib]

lemma pair_add_left (r : V → ℕ) (c c' d : V → ℤ) :
    pair r (c+c') d = pair r c d + pair r c' d := by
  simp only [pair,Pi.add_apply,add_mul,Finset.sum_add_distrib]

lemma pair_add_right (r : V → ℕ) (c d d' : V → ℤ) :
    pair r c (d+d') = pair r c d + pair r c d' := by
  simp only [pair,Pi.add_apply,mul_add,add_mul,Finset.sum_add_distrib]

lemma pair_swap (r : V → ℕ) (c d : V → ℤ) : pair r c d = -pair r d c := by
  unfold pair
  rw [Finset.sum_comm]
  simp only [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [sign_swap, mul_neg, mul_comm (c i)]

/-- Comparing a first block against a second one amounts to multiplying
the total fluxes. -/
lemma ahead (before : ∀ i j, c i ≠ 0 → d j ≠ 0 → r i < r j) :
    pair r c d = mass c * mass d := by
  unfold pair mass
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hc : c i = 0
  · simp [hc]
  by_cases hd : d j = 0
  · simp [hd]
  rw [sign_lt (before i j hc hd),mul_one]

lemma pair_blocks {c' d' : V → ℤ}
    (left : ∀ i j, c i ≠ 0 → d' j ≠ 0 → r i < r j)
    (right : ∀ i j, d i ≠ 0 → c' j ≠ 0 → r i < r j) :
    pair r (c+c') (d+d') = pair r c d + pair r c' d' +
      (mass c * mass d' - mass d * mass c') := by
  rw [pair_add_left,pair_add_right,pair_add_right,pair_swap r c' d,ahead left,ahead right]
  ring

/-- For balanced rows the interaction between a first block and its
complement vanishes. Only internal comparisons remain. -/
lemma pair_cut (c d : V → ℤ) (A : Set V) (hc : mass c = 0) (hd : mass d = 0)
    (before : ∀ i ∈ A, ∀ j ∉ A, (c i ≠ 0 ∨ d i ≠ 0) → (c j ≠ 0 ∨ d j ≠ 0) → r i < r j) :
    pair r c d = pair r (keep A c) (keep A d) + pair r (keep Aᶜ c) (keep Aᶜ d) := by
  have cm : mass (keep A c) + mass (keep Aᶜ c) = 0 := by
    rw [← mass_add, ← keep_split, hc]
  have dm : mass (keep A d) + mass (keep Aᶜ d) = 0 := by
    rw [← mass_add, ← keep_split, hd]
  calc
    pair r c d = pair r (keep A c + keep Aᶜ c) (keep A d + keep Aᶜ d) :=
      congrArg₂ (pair r) (keep_split A c) (keep_split A d)
    _ = _ := by
      rw [pair_blocks ?_ ?_]
      · rw [show mass (keep Aᶜ c) = -mass (keep A c) by omega,
          show mass (keep Aᶜ d) = -mass (keep A d) by omega]
        ring
      · exact fun i j hi hj => before i (keep_ne hi).1 j (keep_ne hj).1
          (.inl (keep_ne hi).2) (.inr (keep_ne hj).2)
      · exact fun i j hi hj => before i (keep_ne hi).1 j (keep_ne hj).1
          (.inr (keep_ne hi).2) (.inl (keep_ne hj).2)

/-- A singleton contributes no internal comparison. -/
lemma pair_atom (r : V → ℕ) (c d : V → ℤ) (A : Set V)
    (single : ∀ i ∈ A, ∀ j ∈ A, c i ≠ 0 → d j ≠ 0 → i = j) :
    pair r (keep A c) (keep A d) = 0 := by
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  by_cases hi : keep A c i = 0
  · simp [hi]
  by_cases hj : keep A d j = 0
  · simp [hj]
  have eq := single i (keep_ne hi).1 j (keep_ne hj).1 (keep_ne hi).2 (keep_ne hj).2
  simp [eq]

/-- Concatenate the A part of r with the remaining part of s. -/
def append (A : Set V) (r s : V → ℕ) (i : V) :=
  if i ∈ A then r i else Finset.univ.sup r + 1 + s i

variable {i j : V}

lemma append_lt (r s : V → ℕ) (hi : i ∈ A) (hj : j ∉ A) :
    append A r s i < append A r s j := by
  have le : r i ≤ Finset.univ.sup r := Finset.le_sup (f := r) (Finset.mem_univ _)
  rw [append,append,ite_eq_left hi,ite_eq_right hj]
  omega

lemma append_in (r s : V → ℕ) (hi : i ∈ A) (hj : j ∈ A) :
    sign (append A r s i) (append A r s j) = sign (r i) (r j) := by
  simp [append,hi,hj]

lemma append_out (r s : V → ℕ) (hi : i ∉ A) (hj : j ∉ A) :
    sign (append A r s i) (append A r s j) = sign (s i) (s j) := by
  simp [append,hi,hj,sign]

lemma append_inj (hr : Set.InjOn r (B ∩ A)) (hs : Set.InjOn s (B \ A)) :
    Set.InjOn (append A r s) B := by
  intro i hi j hj eq
  by_cases a : i ∈ A <;> by_cases b : j ∈ A
  · exact hr ⟨hi,a⟩ ⟨hj,b⟩ (by simpa [append,a,b] using eq)
  · exact ((append_lt r s a b).ne eq).elim
  · exact ((append_lt r s b a).ne eq.symm).elim
  · exact hs ⟨hi,a⟩ ⟨hj,b⟩ (by simpa [append,a,b] using eq)

/-- The support bound on a circulation, in the form used to transfer
comparisons between rotations. -/
lemma adj {c : V → V → ℤ} {G : SimpleGraph V} (hc : Circulation G c) (h : c i j ≠ 0) :
    G.Adj i j := by_contra fun off => h (hc.support _ _ off)

#print axioms keep_in
#print axioms keep_out
#print axioms keep_ne
#print axioms keep_split
#print axioms mass_add
#print axioms pair_add_left
#print axioms pair_add_right
#print axioms pair_swap
#print axioms ahead
#print axioms pair_blocks
#print axioms pair_cut
#print axioms pair_atom
#print axioms append_lt
#print axioms append_in
#print axioms append_out
#print axioms append_inj
#print axioms adj

end GNRS.Column.Spin
