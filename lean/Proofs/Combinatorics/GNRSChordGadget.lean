import Proofs.Combinatorics.GNRSChordLayers
import Proofs.Combinatorics.GNRSBendPairGrid

/-!
# Successive long jumps force a clique

Stack the two banks with the innermost layers meeting at the seam.
A four-rung block gives two columns of this grid. Between these columns
the jump and an ordinary rung supply the two diagonal contacts. The
adjacent transpositions in the existing crossed-grid proof now yield
a clique. Both orientations are allowed.
-/

noncomputable section
namespace GNRS.Bend
open SimpleGraph Grid.Route

variable {V : Type*} {G : SimpleGraph V} {n q p h : ℕ} {M : Family n}
  {o : Fin n} {f : Bool} {c r : ℕ}

namespace JumpBlocks.Ports
variable {S : JumpBlocks M o f q} {A : Annulus G M h} (P : S.Ports A)

/-- The two innermost grid rows have indices 2p and 2p+1. -/
def stack (p c r : ℕ) :=
  if r ≤ 2*p then P.cell true c (2*p-r) else P.cell false c (r-(2*p+1))

lemma upper (hr : r ≤ 2*p) : P.stack p c r = P.cell true c (2*p-r) :=
  ite_eq_left hr

lemma lower (hr : 2*p < r) : P.stack p c r = P.cell false c (r-(2*p+1)) :=
  ite_eq_right hr.not_ge

/-- A bank uses depth 0 for the terminals and depths 1 through
2p+1 for ordinary grid cells. The upper half is traversed inward. -/
def pairs (room : p+1 ≤ h) : PairGrid G p q where
  cell := P.stack p
  conn c r hc hr := by
    by_cases e : r ≤ 2*p
    · rw [P.upper e]
      exact P.cell_conn _ hc (by omega)
    · rw [P.lower (lt_of_not_ge e)]
      exact P.cell_conn _ hc (by omega)
  dis c d r s hc hd hr hs ne := by
    unfold stack
    split_ifs
    · exact P.cell_dis hc hd (by omega) (by omega) (.inr (by omega))
    · exact P.cell_dis hc hd (by omega) (by omega) (.inl (by decide))
    · exact P.cell_dis hc hd (by omega) (by omega) (.inl (by decide))
    · exact P.cell_dis hc hd (by omega) (by omega) (.inr (by omega))
  horiz c r hc hr := by
    unfold stack
    split <;> exact P.cell_horiz _ hc (by omega)
  vert c r hc hr ne := by
    by_cases e : r < 2*p
    · rw [P.upper e.le, P.upper e, show 2*p-r = 2*p-(r+1)+1 by omega]
      exact (P.cell_vert true hc (by omega)).symm
    · rw [P.lower (by omega),P.lower (by omega),
        show r+1-(2*p+1) = r-(2*p+1)+1 by omega]
      exact P.cell_vert false hc (by omega)
  down i hi := by
    rw [P.upper le_rfl,P.lower (by omega),Nat.sub_self,Nat.sub_self]
    exact (P.down i hi).mono (P.sub_port _ _) (P.sub_port _ _)
  up i hi := by
    rw [P.lower (by omega),P.upper le_rfl,Nat.sub_self,Nat.sub_self]
    exact (P.up i hi).mono (P.sub_port _ _) (P.sub_port _ _)

#print axioms stack
#print axioms upper
#print axioms lower
#print axioms pairs

end JumpBlocks.Ports
namespace Annulus
variable (A : Annulus G M h) (S : JumpBlocks M o f q) {E : ℕ → Set V}

/-- Each necessary exterior bridge is absorbed in the upper left
cell of its own pair, inside the original host. -/
def jump_pairs (br : S.Bridges A E) (room : p+1 ≤ h) : PairGrid G p q :=
  br.ports.pairs room

/-- The successive-block case of the leap obstruction, for direct
jumps and for jumps formed by pairing disjoint outside contacts. -/
theorem jump_clique (br : S.Bridges A E) (room : p+1 ≤ h) (wide : PairGrid.needed p ≤ q) :
    Problem.Minor (completeGraph (Fin p)) G :=
  (A.jump_pairs S br room).clique wide

#print axioms jump_pairs
#print axioms jump_clique
end Annulus
end GNRS.Bend
