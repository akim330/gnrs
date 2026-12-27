import Proofs.Combinatorics.GNRSStripMarks

/-!
# One side of a transaction belt

A wing has level zero along the old rim and k further levels
outside the active society. Each level-zero cell is the whole
contiguous block assigned to its selected pin. Reflecting a wing
reverses both the sequence of blocks and each block individually.
-/

namespace GNRS.Strip
open SimpleGraph Flat Disc Set

variable {V : Type*} {G : SimpleGraph V} {S : Set V} {k w i j r : ℕ}

/-- A one-sided mesh starting with a row of actual rim arcs. -/
structure Wing (G : SimpleGraph V) (S : Set V) (w k : ℕ) extends Mesh G w (k+1) where
  block : ℕ → List V
  pin : ℕ → V
  point : ∀ ⦃i⦄, i < w → pin i ∈ block i
  nd : ∀ ⦃i⦄, i < w → (block i).Nodup
  chain : ∀ ⦃i⦄, i < w → (block i).IsChain G.Adj
  first : ∀ ⦃i⦄, i < w → cell i 0 = nodes (block i)
  sub : ∀ ⦃i⦄, i < w → cell i 0 ⊆ S
  off : ∀ ⦃i r⦄, i < w → 0 < r → r ≤ k → Disjoint S (cell i r)

namespace Wing

variable (A : Wing G S w k)

def footprint := A.toMesh.marks

def rim := arc A.block 0 w

theorem place (hi : i < w) : A.pin i ∈ A.cell i 0 := by
  rw [A.first hi]
  exact A.point hi

theorem rim_mem {z} : z ∈ A.rim ↔ ∃ i < w, z ∈ A.cell i 0 := by
  rw [rim,arc_mem]
  constructor
  · rintro ⟨i,_,hi,mem⟩
    exact ⟨i,hi,by rw [A.first hi]; exact mem⟩
  rintro ⟨i,hi,mem⟩
  rw [A.first hi] at mem
  exact ⟨i,Nat.zero_le _,hi,mem⟩

theorem here (hi : i < w) (hr : r ≤ k) : A.cell i r ⊆ A.footprint :=
  A.toMesh.marked hi (Nat.lt_succ_of_le hr)

private theorem inv (hi : i < w) : w-1-i < w := by omega

/-- Reflection keeps the original graph edges. -/
def flip : Wing G S w k where
  cell i := A.cell (w-1-i)
  conn _ _ hi hr := A.conn (inv hi) hr
  dis _ _ _ _ hi hr hj hs ne := A.dis (inv hi) hr (inv hj) hs (by omega)
  hor i r hi hr := by
    have e := (A.hor (x := w-1-(i+1)) (by omega) hr).symm
    rw [show w-1-(i+1)+1 = w-1-i by omega] at e
    exact e
  ver _ _ hi hr := A.ver (inv hi) hr
  cover _ _ hi hr := A.cover (inv hi) hr
  block i := (A.block (w-1-i)).reverse
  pin i := A.pin (w-1-i)
  point _ hi := List.mem_reverse.mpr (A.point (inv hi))
  nd _ hi := List.nodup_reverse.mpr (A.nd (inv hi))
  chain _ hi := List.isChain_reverse.mpr ((A.chain (inv hi)).imp fun _ _ e => e.symm)
  first _ hi := by rw [nodes_reverse]; exact A.first (inv hi)
  sub _ hi := A.sub (inv hi)
  off _ _ hi hr hk := A.off (inv hi) hr hk

theorem flip_sub : A.flip.footprint ⊆ A.footprint := by
  rintro v ⟨i,hi,r,hr,h⟩
  exact A.here (inv hi) (Nat.le_of_lt_succ hr) h

/-- Reading the reflected bank from left to right recovers the
reverse of the whole original arc. -/
theorem flip_rim : A.flip.rim = A.rim.reverse := by
  have partial' (r) (hr : r ≤ w) : arc A.flip.block 0 r = (arc A.block (w-r) w).reverse := by
    induction r with
    | zero => simp [arc,indices]
    | succ r ih =>
      rw [← arc_add A.flip.block (Nat.zero_le r) (by omega),arc_single,ih (by omega)]
      have lt : w-(r+1)+1 = w-r := by omega
      rw [← arc_add A.block (l := w-(r+1)) (i := w-(r+1)+1) (by omega) (by omega),arc_single,
        List.reverse_append,lt,show w-(r+1) = w-1-r by omega]
      rfl
  simpa only [rim,Nat.sub_self] using partial' w le_rfl

#print axioms flip
#print axioms flip_rim

end Wing
end GNRS.Strip
