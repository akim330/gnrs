import Proofs.Combinatorics.GNRSGridRouteBand

/-!
# Moving connected branches in a grid with two-way crossings

The grid is a minor model in the host graph. Each cell is a connected
set of host vertices. It has ordinary grid edges and, at a fixed pair
of central rows, both diagonals between successive columns. This file
gives a one-column extension preserving connectedness and disjointness,
and parallel shifts of any permutation of a row of separated branches.
-/

namespace GNRS.Bend
open SimpleGraph Grid.Route

variable {V : Type*} {G : SimpleGraph V} {p w : ℕ}

/-- The last column is w. The rows are numbered 0 through 4p+1. The
diagonals join rows 2p and 2p+1, with 2p ordinary rows on either side.
Only cells in the stated ranges are used. -/
structure CrossGrid (G : SimpleGraph V) (p w : ℕ) where
  cell : ℕ → ℕ → Set V
  conn : ∀ ⦃c r⦄, c ≤ w → r ≤ 4*p+1 → (G.induce (cell c r)).Connected
  dis : ∀ ⦃c d r s⦄, c ≤ w → d ≤ w → r ≤ 4*p+1 → s ≤ 4*p+1 →
    c ≠ d ∨ r ≠ s → Disjoint (cell c r) (cell d s)
  horiz : ∀ ⦃c r⦄, c < w → r ≤ 4*p+1 → Touch G (cell c r) (cell (c+1) r)
  vert : ∀ ⦃c r⦄, c ≤ w → r < 4*p+1 → Touch G (cell c r) (cell c (r+1))
  down : ∀ ⦃c⦄, c < w → Touch G (cell c (2*p)) (cell (c+1) (2*p+1))
  up : ∀ ⦃c⦄, c < w → Touch G (cell c (2*p+1)) (cell (c+1) (2*p))

namespace CrossGrid

variable {A : CrossGrid G p w} {c b d : ℕ} {z r s : Fin p → ℕ}
  {B C D : Fin p → Set V} {π : Equiv.Perm (Fin p)}

/-- Connected branch sets with one current cell apiece and no vertices
in cells of later columns. -/
structure Front (A : CrossGrid G p w) (c : ℕ) (z : Fin p → ℕ)
    (B : Fin p → Set V) : Prop where
  conn : ∀ i, (G.induce (B i)).Connected
  dis : ∀ i j, i ≠ j → Disjoint (B i) (B j)
  end_cell : ∀ i, A.cell c (z i) ⊆ B i
  clear : ∀ i, ∀ ⦃d r⦄, c < d → d ≤ w → r ≤ 4*p+1 → Disjoint (B i) (A.cell d r)

private theorem glue {S T : Set V} (sc : (G.induce S).Connected)
    (tc : (G.induce T).Connected) (e : Touch G S T) : (G.induce (S ∪ T)).Connected := by
  obtain ⟨x,hx,y,hy,xy⟩ := e
  exact connected_induce_union sc.preconnected tc.preconnected hx hy xy

/-- A pair of equal or consecutive cells in one column is connected. -/
private theorem vertical (A : CrossGrid G p w) (hc : c ≤ w)
    (hb : b ≤ 4*p+1) (hd : d ≤ 4*p+1) (bd : b ≤ d+1) (db : d ≤ b+1) :
    (G.induce (A.cell c b ∪ A.cell c d)).Connected := by
  rcases lt_trichotomy b d with lt | eq | gt
  · have e : d = b+1 := by omega
    subst d
    exact glue (A.conn hc hb) (A.conn hc hd) (A.vert hc hd)
  · rw [eq,Set.union_self]
    exact A.conn hc hd
  have e : b = d+1 := by omega
  subst b
  exact glue (A.conn hc hb) (A.conn hc hd) (A.vert hc hb).symm

/-- Append one new column. A branch enters on row r and may take one
vertical edge to s. The two rows used by each branch must avoid the
two used by every other branch. -/
theorem Front.step (F : A.Front c z B) (room : c < w)
    (bound : ∀ i, r i ≤ 4*p+1 ∧ s i ≤ 4*p+1)
    (enter : ∀ i, Touch G (A.cell c (z i)) (A.cell (c+1) (r i)))
    (turn : ∀ i, r i ≤ s i + 1 ∧ s i ≤ r i + 1)
    (sep : ∀ i j, i ≠ j → r i ≠ r j ∧ r i ≠ s j ∧ s i ≠ r j ∧ s i ≠ s j) :
    ∃ C, A.Front (c+1) s C ∧ B ≤ C := by
  let more (i) := A.cell (c+1) (r i) ∪ A.cell (c+1) (s i)
  have fresh (i j) : Disjoint (B i) (more j) := Set.disjoint_union_right.mpr
    ⟨F.clear i (Nat.lt_succ_self _) room (bound j).1,
      F.clear i (Nat.lt_succ_self _) room (bound j).2⟩
  have unique (i j) (ne : i ≠ j) : Disjoint (more i) (more j) := by
    obtain ⟨rr,rs,sr,ss⟩ := sep i j ne
    exact Set.disjoint_union_left.mpr ⟨Set.disjoint_union_right.mpr
      ⟨A.dis room room (bound i).1 (bound j).1 (.inr rr),
        A.dis room room (bound i).1 (bound j).2 (.inr rs)⟩,Set.disjoint_union_right.mpr
      ⟨A.dis room room (bound i).2 (bound j).1 (.inr sr),
        A.dis room room (bound i).2 (bound j).2 (.inr ss)⟩⟩
  refine ⟨fun i => B i ∪ more i,⟨?_,?_,fun _ _ h => .inr (.inr h),?_⟩,
    fun _ => Set.subset_union_left⟩
  · intro i
    exact glue (F.conn i) (vertical A room (bound i).1 (bound i).2 (turn i).1 (turn i).2)
      ((enter i).mono (F.end_cell i) Set.subset_union_left)
  · intro i j ne
    exact Set.disjoint_union_left.mpr
      ⟨Set.disjoint_union_right.mpr ⟨F.dis i j ne,fresh i j⟩,
       Set.disjoint_union_right.mpr ⟨(fresh j i).symm,unique i j ne⟩⟩
  intro i d t cd hd ht
  exact Set.disjoint_union_left.mpr ⟨F.clear i (by omega) hd ht,Set.disjoint_union_left.mpr
    ⟨A.dis room hd (bound i).1 ht (.inl cd.ne),A.dis room hd (bound i).2 ht (.inl cd.ne)⟩⟩

/-- One empty row between adjacent positions permits simultaneous
vertical movement without a collision. The permutation gives the
current slot for each branch label. -/
def row (π : Equiv.Perm (Fin p)) (b : ℕ) (i : Fin p) := b + 2*(π i).val

theorem row_bound (hb : b ≤ 2*p) (π : Equiv.Perm (Fin p)) (i) : row π b i ≤ 4*p+1 := by
  unfold row
  omega

/-- Initialization at the first column. -/
theorem start (A : CrossGrid G p w) (π : Equiv.Perm (Fin p)) :
    ∃ B, A.Front 0 (row π 0) B := by
  have bd := row_bound (Nat.zero_le _) π
  refine ⟨fun i => A.cell 0 (row π 0 i),⟨fun i => A.conn (Nat.zero_le _) (bd i),
    ?_,fun _ => Set.Subset.refl _,?_⟩⟩
  · intro i j ne
    have apart := π.injective.ne ne
    exact A.dis (Nat.zero_le _) (Nat.zero_le _) (bd i) (bd j) (.inr (by unfold row; omega))
  intro i d r cd hd hr
  exact A.dis (Nat.zero_le _) hd (bd i) hr (.inl cd.ne)

/-- Move the entire array by one row in either direction. -/
theorem Front.shift (F : A.Front c (row π b) B) (room : c < w)
    (hb : b ≤ 2*p) (hd : d ≤ 2*p) (bd : b ≤ d+1) (db : d ≤ b+1) :
    ∃ C, A.Front (c+1) (row π d) C ∧ B ≤ C := by
  refine F.step (r := row π b) room
    (fun i => ⟨row_bound hb π i,row_bound hd π i⟩)
    (fun i => A.horiz room (row_bound hb π i)) ?_ ?_
  · intro i
    unfold row
    omega
  intro i j ne
  have apart := π.injective.ne ne
  unfold row
  omega

/-- Starting at offset zero, shift to any requested offset b. The
intermediate cells are retained to certify distinct rows and columns
of the underlying grid in the eventual clique model. -/
theorem Front.raise (F : A.Front c (row π 0) B) (hb : b ≤ 2*p) (room : c+b ≤ w) :
    ∃ C, A.Front (c+b) (row π b) C ∧ B ≤ C ∧
      ∀ i d, d ≤ b → A.cell (c+d) (row π d i) ⊆ C i := by
  induction b with
  | zero =>
    exact ⟨B,F,le_rfl,fun i d hd => (Nat.eq_zero_of_le_zero hd).symm ▸ F.end_cell i⟩
  | succ b ih =>
    obtain ⟨C,front,sub,hist⟩ := ih (by omega) (by omega)
    obtain ⟨D,last,inc⟩ := front.shift (by omega) (by omega) hb (by omega) le_rfl
    refine ⟨D,last,sub.trans inc,?_⟩
    intro i d hd
    rcases hd.eq_or_lt with rfl | lt
    · exact last.end_cell i
    exact (hist i d (Nat.le_of_lt_succ lt)).trans (inc i)

/-- Return all branches to offset zero, preserving the permutation. -/
theorem Front.lower (F : A.Front c (row π b) B) (hb : b ≤ 2*p) (room : c+b ≤ w) :
    ∃ C, A.Front (c+b) (row π 0) C ∧ B ≤ C := by
  induction b generalizing B c with
  | zero => exact ⟨B,F,le_rfl⟩
  | succ b ih =>
    obtain ⟨C,next,inc⟩ := F.shift (d := b) (by omega) hb (by omega) le_rfl (by omega)
    obtain ⟨D,last,sub⟩ := ih next (by omega) (by omega)
    rw [show c + (b+1) = c+1+b by omega]
    exact ⟨D,last,inc.trans sub⟩

#print axioms Front.step
#print axioms Front.shift
#print axioms Front.raise
#print axioms Front.lower

end CrossGrid
end GNRS.Bend
