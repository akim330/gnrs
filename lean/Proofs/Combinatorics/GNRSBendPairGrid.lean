import Proofs.Combinatorics.GNRSBendClique

/-!
# Two ordinary grids joined by a matching of adjacent crossed pairs

The central seam of the two grids need not have any vertical edges.
Keep four successive columns in each group. One pair of crossed edges
supplies the vertical seam edge within a group. The next pair straddles
the boundary of two groups and supplies both required diagonals.
-/

namespace GNRS.Bend
open SimpleGraph Grid.Route

variable {V : Type*} {G : SimpleGraph V} {p q w : ℕ}

/-- There are 2q columns on each side of the seam. The upper grid
occupies rows 0 through 2p, the lower grid rows 2p+1 through 4p+1. -/
structure PairGrid (G : SimpleGraph V) (p q : ℕ) where
  cell : ℕ → ℕ → Set V
  conn : ∀ ⦃c r⦄, c < 2*q → r ≤ 4*p+1 → (G.induce (cell c r)).Connected
  dis : ∀ ⦃c d r s⦄, c < 2*q → d < 2*q → r ≤ 4*p+1 → s ≤ 4*p+1 →
    c ≠ d ∨ r ≠ s → Disjoint (cell c r) (cell d s)
  horiz : ∀ ⦃c r⦄, c+1 < 2*q → r ≤ 4*p+1 → Touch G (cell c r) (cell (c+1) r)
  vert : ∀ ⦃c r⦄, c < 2*q → r < 4*p+1 → r ≠ 2*p → Touch G (cell c r) (cell c (r+1))
  down : ∀ ⦃i⦄, i < q → Touch G (cell (2*i) (2*p)) (cell (2*i+1) (2*p+1))
  up : ∀ ⦃i⦄, i < q → Touch G (cell (2*i) (2*p+1)) (cell (2*i+1) (2*p))

namespace PairGrid

variable (A : PairGrid G p q) {c d r s t : ℕ}

/-- Four cells of one row. Numbering the first selected column 1
puts each cut between the two columns of a crossed pair. -/
def group (c r : ℕ) := {v | ∃ t, 4*c+1 ≤ t ∧ t ≤ 4*c+4 ∧ v ∈ A.cell t r}

theorem sub (lo : 4*c+1 ≤ t) (hi : t ≤ 4*c+4) :
    A.cell t r ⊆ A.group c r := fun _ h => ⟨t,lo,hi,h⟩

/-- Glue cells in one horizontal segment, stopping at column d. -/
private theorem segment (cd : c ≤ d) (hd : d < 2*q) (hr : r ≤ 4*p+1) :
    (G.induce {v | ∃ t, c ≤ t ∧ t ≤ d ∧ v ∈ A.cell t r}).Connected := by
  induction d, cd using Nat.le_induction with
  | base =>
    have eq : {v | ∃ t, c ≤ t ∧ t ≤ c ∧ v ∈ A.cell t r} = A.cell c r := by
      ext v
      exact ⟨fun ⟨_,a,b,h⟩ => (le_antisymm b a) ▸ h,fun h => ⟨c,le_rfl,le_rfl,h⟩⟩
    rw [eq]
    exact A.conn hd hr
  | succ d cd ih =>
    let U := {v | ∃ t, c ≤ t ∧ t ≤ d ∧ v ∈ A.cell t r}
    have eq : {v | ∃ t, c ≤ t ∧ t ≤ d+1 ∧ v ∈ A.cell t r} = U ∪ A.cell (d+1) r := by
      ext v
      constructor
      · rintro ⟨t,a,b,h⟩
        rcases b.eq_or_lt with rfl | lt
        · exact .inr h
        exact .inl ⟨_,a,Nat.le_of_lt_succ lt,h⟩
      rintro (⟨t,a,b,h⟩ | h)
      · exact ⟨t,a,by omega,h⟩
      exact ⟨d+1,by omega,le_rfl,h⟩
    rw [eq]
    obtain ⟨x,hx,y,hy,e⟩ := A.horiz hd hr
    have mem : x ∈ U := ⟨d,cd,le_rfl,hx⟩
    exact connected_induce_union (ih (by omega)).preconnected
      (A.conn hd hr).preconnected mem hy e

/-- The two diagonals at each boundary of successive groups remain
available after the contraction. -/
def grid (wide : 2*w+3 ≤ q) : CrossGrid G p w where
  cell := A.group
  conn _ _ hc hr := A.segment (by omega) (by omega) hr
  dis c d r s hc hd hr hs ne := by
    apply Set.disjoint_left.mpr
    rintro v ⟨a,al,ah,ha⟩ ⟨b,bl,bh,hb⟩
    exact Set.disjoint_left.mp
      (A.dis (c := a) (d := b) (by omega) (by omega) hr hs (by omega)) ha hb
  horiz c _ hc hr := by
    exact (A.horiz (c := 4*c+4) (by omega) hr).mono
      (A.sub (by omega) le_rfl) (A.sub (by omega) (by omega))
  vert c r hc hr := by
    by_cases seam : r = 2*p
    · subst r
      exact (A.down (i := 2*c+1) (by omega)).mono
        (A.sub (by omega) (by omega)) (A.sub (by omega) (by omega))
    exact (A.vert (c := 4*c+1) (by omega) hr seam).mono
      (A.sub le_rfl (by omega)) (A.sub le_rfl (by omega))
  down c hc := (A.down (i := 2*c+2) (by omega)).mono
    (A.sub (by omega) (by omega)) (A.sub (by omega) (by omega))
  up c hc := (A.up (i := 2*c+2) (by omega)).mono
    (A.sub (by omega) (by omega)) (A.sub (by omega) (by omega))

/-- Number of nested crossing pairs sufficient to force the minor. -/
def needed (p : ℕ) := 2*CrossGrid.span p + 3

include A in
theorem clique (wide : needed p ≤ q) :
    Problem.Minor (completeGraph (Fin p)) G :=
  (A.grid (w := CrossGrid.span p) wide).clique le_rfl

#print axioms grid
#print axioms clique

end PairGrid
end GNRS.Bend
