import Proofs.Combinatorics.GNRSChannelAnnulusBase
import Proofs.Combinatorics.GNRSStripArcList

/-!
# Reading an entire channel from a chosen cut

The cut is specified by a column. At every depth the row of blocks
starting there is an actual rotation of the original wheel. Arcs
in this order retain all the vertices in the indicated blocks.
-/

namespace GNRS.Flat
open SimpleGraph Disc Set List Strip

variable {V : Type*} {G : SimpleGraph V} {n i j l r : ℕ} (o : Fin n)

/-- Position i after cutting just before column o. -/
def spin (o : Fin n) (i : ℕ) : Fin n := ⟨(i+o.val)%n,Nat.mod_lt _ (Nat.zero_lt_of_lt o.isLt)⟩

theorem spin_clock (hi : i < n) : Bend.clock o (spin o i) = o.val+i := by
  have e : (spin o i).val = (i+o.val)%n := rfl
  by_cases small : i+o.val < n
  · rw [Nat.mod_eq_of_lt small] at e
    unfold Bend.clock
    split <;> omega
  rw [Nat.mod_eq_sub_mod (le_of_not_gt small),Nat.mod_eq_of_lt (by omega)] at e
  unfold Bend.clock
  split <;> omega

theorem spin_inj (hi : i < n) (hj : j < n) (eq : spin o i = spin o j) : i = j := by
  have a := spin_clock o hi
  rw [eq,spin_clock o hj] at a
  omega

theorem spin_step (hi : i+1 < n) : Boundary.Next (spin o i) (spin o (i+1)) := by
  apply Channel.clock_step (o := o)
  rw [spin_clock o (by omega),spin_clock o hi]
  omega

/-- The natural offset of a column after changing the cut. -/
def offset (o j : Fin n) := Bend.clock o j - o.val

theorem offset_lt (j : Fin n) : offset o j < n := by
  unfold offset Bend.clock
  split <;> omega

theorem offset_mono {x y : Fin n} (lt : Bend.clock o x < Bend.clock o y) :
    offset o x < offset o y := by
  have bound : o.val ≤ Bend.clock o x := by unfold Bend.clock; split <;> omega
  unfold offset
  omega

theorem spin_offset (j : Fin n) : spin o (offset o j) = j := by
  apply Bend.clock_injective o
  rw [spin_clock o (offset_lt o j)]
  have : o.val ≤ Bend.clock o j := by unfold Bend.clock; split <;> omega
  unfold offset
  omega

private theorem spin_range :
    (indices 0 n).map (spin o) = (finRange n).rotate o.val := by
  apply List.ext_getElem
  · simp [indices]
  intro i left right
  apply Fin.ext
  simp [indices,spin]

namespace Wheel

variable (W : Wheel G n)

/-- A contiguous run of whole wheel blocks. -/
def run (W : Wheel G n) (o : Fin n) (l r : ℕ) :=
  arc (fun i => W.block (spin o i)) l r

theorem rotation : W.rim ~r W.run o 0 n := by
  unfold run arc
  rw [← List.flatMap_map,spin_range]
  exact flat_rotation W.block (show finRange n ~r (finRange n).rotate o.val from ⟨_,rfl⟩)

theorem run_infix (lr : l ≤ r) (rn : r ≤ n) : W.run o l r <:+: W.run o 0 n := by
  unfold run
  exact ⟨_,_,by rw [arc_add _ (Nat.zero_le l) lr,arc_add _ (Nat.zero_le r) rn]⟩

theorem run_neat (lr : l ≤ r) (rn : r ≤ n) : (W.run o l r).Nodup :=
  (W.rotation o).nodup_iff.mp W.neat |>.sublist (W.run_infix o lr rn).sublist

theorem run_chain (lr : l ≤ r) (rn : r ≤ n) : (W.run o l r).IsChain G.Adj := by
  have all : (W.run o 0 n).IsChain G.Adj := by
    rw [List.isChain_iff_forall_rel_of_append_cons_cons]
    intro a b L R eq
    have h : Step (W.run o 0 n) a b := ⟨L,R,eq⟩
    exact W.circuit.edge (h.next.rotate (W.rotation o).symm)
  exact all.infix (W.run_infix o lr rn)

theorem contains (li : l ≤ i) (ir : i < r) :
    nodes (W.block (spin o i)) ⊆ nodes (W.run o l r) :=
  fun _ h => arc_mem.mpr ⟨i,li,ir,h⟩

theorem adjacent (li : l < i) (ir : i < r) (rn : r ≤ n) :
    Touch G (nodes (W.run o l i)) (nodes (W.run o i r)) := by
  have step := spin_step o (i := i-1) (by omega)
  rw [Nat.sub_add_cancel (show 1 ≤ i by omega)] at step
  exact ⟨_,W.contains o (show l ≤ i-1 by omega) (by omega) (W.line _).finish,
    _,W.contains o le_rfl ir (W.line _).start,W.join _ _ step⟩

#print axioms rotation
#print axioms run_chain
#print axioms adjacent

end Wheel
end GNRS.Flat
