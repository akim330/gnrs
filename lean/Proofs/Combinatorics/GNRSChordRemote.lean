import Proofs.Combinatorics.GNRSChordClique
import Proofs.Combinatorics.GNRSChordSlots

/-!
# Combining pairs of jumps at remote sites

In a sequence of jumps with increasing active ranks, join the remote
ends of consecutive pairs by intervals on the rim. Strict monotonicity
in either direction makes these intervals disjoint. Since the remote
ends lie on one bank and their ranks are separated from every active
rank on the same side, the intervals avoid the two active bank hulls.
Each pair therefore supplies one jump through its own exterior bridge.
-/

namespace GNRS.Chord
open SimpleGraph Bend

variable {n h w q t : ℕ} {V : Type*} {G : SimpleGraph V} {M : Family n}
  {o : Fin n} {f : Bool}

/-- Ordered pairs of sites span disjoint closed arcs even when the
remote sequence is read backwards. -/
lemma arc_disjoint {b : Fin (2*q) → Fin n}
    (remote : StrictMono (clock o ∘ b) ∨ StrictAnti (clock o ∘ b))
    {i j k l : Fin (2*q)} (ij : i < j) (jk : j < k) (kl : k < l) :
    Disjoint (arc o (b i) (b j)) (arc o (b k) (b l)) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨hi,hj⟩ ⟨hk,hl⟩
  rcases remote with up | down
  · have a : clock o (b i) < clock o (b j) := up ij
    have b' : clock o (b j) < clock o (b k) := up jk
    have c : clock o (b k) < clock o (b l) := up kl
    omega
  · have a : clock o (b j) < clock o (b i) := down ij
    have b' : clock o (b k) < clock o (b j) := down jk
    have c : clock o (b l) < clock o (b k) := down kl
    omega

/-- A sequence of 2q jumps to a remote interval yields q pairs of
crossing contacts. Only the active ends require gaps in rank from
each other. The remote ends require strict order on the rim. -/
theorem ordered_remote (A : Annulus G M h) (R : Rungs M o f w)
    (a b : Fin (2*q) → Fin n) (hq : 0 < q)
    (jump : ∀ i, ({a i,b i} : Bend.Chord n) ∈ M)
    (free : ∀ i, R.free (a i) ∧ R.free (b i))
    (margin : ∀ i, 2 ≤ R.rank (a i) ∧ R.rank (a i) + 2 ≤ w)
    (order : ∀ i j, i < j → R.rank (a i) + 2 ≤ R.rank (a j))
    (remote : StrictMono (clock o ∘ b) ∨ StrictAnti (clock o ∘ b))
    (side : ∀ i j, clock o (b i) < clock o R.cut ↔ clock o (b j) < clock o R.cut)
    (apart : (∀ i j, R.rank (a i) + 2 ≤ R.rank (b j)) ∨
      (∀ i j, R.rank (b j) + 2 ≤ R.rank (a i)))
    (room : t+1 ≤ h) (wide : PairGrid.needed t ≤ q) :
    Problem.Minor (⊤ : SimpleGraph (Fin t)) G := by
  obtain ⟨S,slots,off⟩ := R.slots hq a (fun i => (free i).1) margin order
  -- Extend the finite indices to all naturals for the bridge
  -- interface. Values after the final pair are never used.
  let even (i : ℕ) : Fin (2*q) := ⟨min (2*i) (2*q-1),by omega⟩
  let odd (i : ℕ) : Fin (2*q) := ⟨min (2*i+1) (2*q-1),by omega⟩
  have ev (i : ℕ) (hi : i < q) : (even i).val = 2*i := by dsimp [even]; omega
  have od (i : ℕ) (hi : i < q) : (odd i).val = 2*i+1 := by dsimp [odd]; omega
  have dis (i j : ℕ) (ij : i < j) (hj : j < q) :
      Disjoint (arc o (b (even i)) (b (odd i))) (arc o (b (even j)) (b (odd j))) := by
    apply arc_disjoint remote <;> apply Fin.lt_def.mpr <;> dsimp [even,odd] <;> omega
  refine remote_clique A S (b ∘ even) (b ∘ odd) ?_ ?_ ?_ room wide
  · intro i hi
    refine ⟨a (even i),a (odd i),?_,?_,jump _,jump _⟩
    · rw [show 4*i = 2*(even i).val by rw [ev i hi]; omega]
      exact slots _
    · rw [show 4*i+2 = 2*(odd i).val by rw [od i hi]; omega]
      exact slots _
  · intro i j hi hj ne
    exact (lt_or_gt_of_ne ne).elim (fun h => dis i j h hj) (fun h => (dis j i h hi).symm)
  · intro i _
    apply off _ _ (free (even i)).2 (free (odd i)).2 (side _ _)
    rcases apart with before | after
    · exact .inr fun j => ⟨before j _,before j _⟩
    · exact .inl fun j => ⟨after j _,after j _⟩

#print axioms arc_disjoint
#print axioms ordered_remote
end GNRS.Chord
