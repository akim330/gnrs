import Proofs.Combinatorics.GNRSBendBank

/-!
# Four rungs around a jump

The ordered banks contain blocks of four matching rungs. In each
block, a jump joins the interval containing the first rung to the
interval containing the third. Either endpoint may occur on either
bank. The join may be an edge or a connected set outside the two
banks, for instance a reserved interval of the remaining rim.
-/

namespace GNRS.Bend
open SimpleGraph Grid.Route

variable {V : Type*} {G : SimpleGraph V} {n q h : ℕ} {M : Family n}
  {o : Fin n} {f : Bool}

/-- The banks are separated in the clockwise order, even when the
second bank is read backwards. Each rung joins the two corresponding
strips. Its endpoints may lie anywhere within those strips, allowing
a strip to begin before its rung. -/
structure JumpBlocks (M : Family n) (o : Fin n) (f : Bool) (q : ℕ) where
  X : Bank o true (2*q)
  Y : Bank o f (2*q)
  sep : ∀ i j, i < 4*q → j < 4*q → clock o (X.mark i) < clock o (Y.mark j)
  rung : ∀ i, i < 4*q → ∃ x y, ({x,y} : Chord n) ∈ M ∧
    coord o true (X.mark i) ≤ coord o true x ∧ coord o true x ≤ X.stop i ∧
    coord o f (Y.mark i) ≤ coord o f y ∧ coord o f y ≤ Y.stop i

namespace JumpBlocks

/-- The two strips on the inner rim at one rung form a connected
set since the two cells at the rung endpoints touch. -/
def both (S : JumpBlocks M o f q) (A : Annulus G M h) (j : ℕ) :=
  A.strip S.X j 0 ∪ A.strip S.Y j 0

/-- Each jump may use its own connected exterior bridge. For a
direct edge one can take the corresponding exterior set empty. -/
structure Bridges (S : JumpBlocks M o f q) (A : Annulus G M h) (E : ℕ → Set V) : Prop where
  link : ∀ i, i < q →
    Touch G (S.both A (4*i)) (S.both A (4*i+2)) ∨
      ((G.induce (E i)).Connected ∧ Touch G (S.both A (4*i)) (E i) ∧
        Touch G (E i) (S.both A (4*i+2)))
  dis : ∀ i j, i < q → j < q → i ≠ j → Disjoint (E i) (E j)
  off : ∀ i j r, i < q → j < 4*q → r ≤ 2*h →
    Disjoint (E i) (A.strip S.X j r) ∧ Disjoint (E i) (A.strip S.Y j r)

#print axioms JumpBlocks
#print axioms both
#print axioms Bridges

end JumpBlocks
end GNRS.Bend
