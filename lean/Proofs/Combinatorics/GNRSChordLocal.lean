module

public import Proofs.Combinatorics.GNRSChordClique
public import Proofs.Combinatorics.GNRSChordSlots

/-!
# Successive leap intervals yield a clique minor

For each jump put its two endpoints in consecutive positions in
the common rank order. The two rungs assigned to each position
give a block of four rungs per jump. Its two slots are joined by
the original chord, regardless of the banks of the endpoints.
-/

@[expose] public section

namespace GNRS.Chord
open SimpleGraph Bend

variable {n h w q t : ℕ} {V : Type*} {G : SimpleGraph V} {M : Family n}
  {o : Fin n} {f : Bool}

/-- A list of jumps in disjoint successive rank intervals supplies
the direct contacts for the four-rung clique construction. -/
theorem ordered_direct (A : Annulus G M h) (R : Rungs M o f w)
    (a b : Fin q → Fin n) (hq : 0 < q)
    (jump : ∀ i, ({a i,b i} : Bend.Chord n) ∈ M)
    (free : ∀ i, R.free (a i) ∧ R.free (b i))
    (margin : ∀ i, 2 ≤ R.rank (a i) ∧ R.rank (b i) + 2 ≤ w)
    (pair : ∀ i, R.rank (a i) + 2 ≤ R.rank (b i))
    (order : ∀ i j, i < j → R.rank (b i) + 2 ≤ R.rank (a j))
    (room : t+1 ≤ h) (wide : PairGrid.needed t ≤ q) :
    Problem.Minor (⊤ : SimpleGraph (Fin t)) G := by
  let half (i : Fin (2*q)) : Fin q := ⟨i.val / 2,by omega⟩
  let u (i : Fin (2*q)) := if i.val % 2 = 0 then a (half i) else b (half i)
  have clean (i) : R.free (u i) := by
    unfold u
    split
    · exact (free _).1
    · exact (free _).2
  have bounds (i) : 2 ≤ R.rank (u i) ∧ R.rank (u i) + 2 ≤ w := by
    obtain ⟨lo,hi⟩ := margin (half i)
    have sep := pair (half i)
    unfold u
    split <;> omega
  have gap (i j : Fin (2*q)) (ij : i < j) : R.rank (u i) + 2 ≤ R.rank (u j) := by
    -- The two sites of the same jump appear in even-odd order.
    by_cases same : i.val / 2 = j.val / 2
    · have eq : half i = half j := Fin.ext same
      unfold u
      rw [ite_eq_left (show i.val % 2 = 0 by omega),
        ite_eq_right (show j.val % 2 ≠ 0 by omega),eq]
      exact pair _
    -- Otherwise the gap between the two intervals suffices for
    -- all four choices of their endpoints.
    have between := order (half i) (half j) (show i.val / 2 < j.val / 2 by omega)
    have lo := pair (half i)
    have hi := pair (half j)
    unfold u
    split_ifs <;> omega
  obtain ⟨S,placed,_⟩ := R.slots hq u clean bounds gap
  apply direct_clique A S _ room wide
  intro i hi
  let left : Fin (2*q) := ⟨2*i,by omega⟩
  let right : Fin (2*q) := ⟨2*i+1,by omega⟩
  refine ⟨a ⟨i,hi⟩,b ⟨i,hi⟩,?_,?_,jump _⟩
  · have hit := placed left
    have eq : half left = ⟨i,hi⟩ := Fin.ext (by simp [half,left])
    unfold u at hit
    rw [ite_eq_left (show left.val % 2 = 0 by simp [left]),eq,
      show 2*left.val = 4*i by dsimp [left]; omega] at hit
    exact hit
  · have hit := placed right
    have eq : half right = ⟨i,hi⟩ := Fin.ext (by dsimp [half,right]; omega)
    unfold u at hit
    rw [ite_eq_right (show right.val % 2 ≠ 0 by dsimp [right]; omega),eq,
      show 2*right.val = 4*i+2 by dsimp [right]; omega] at hit
    exact hit
end GNRS.Chord
