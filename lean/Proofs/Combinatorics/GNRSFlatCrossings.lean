import Proofs.Combinatorics.GNRSFlatRail

/-!
# Routing through independent crossings between horizontal bands

Place the two horizontal bands of the mesh above and below a row
of disjoint crossings. The endpoints in the lower band may have
different coordinates from those in the upper band. Extend the last
row of the upper band by the crossing arms. The contacts with the
lower band supply the two diagonals for each consecutive pair.
-/

namespace GNRS.Flat.Mesh
open SimpleGraph Disc

variable {V : Type*} {G : SimpleGraph V} {w h p q : ℕ} {M : Mesh G w h}
  {i j y z : ℕ}

/-- A family of crossing pairs realized by connected sets. Each arm
is numbered by the position at which it meets the upper band. -/
structure Crossings (M : Mesh G w h) (p q : ℕ) where
  l : ℕ
  r : ℕ
  t : ℕ
  b : ℕ
  width : r < w
  room : 2*p ≤ t
  gap : t < b
  height : b+2*p < h
  upper : Rail q l r
  lower : Rail q l r
  arm : ℕ → Set V
  conn : ∀ ⦃i⦄, i < 2*q → (G.induce (arm i)).Connected
  dis : ∀ ⦃i j⦄, i < 2*q → j < 2*q → i ≠ j → Disjoint (arm i) (arm j)
  freeTop : ∀ ⦃i⦄, i < 2*q → Disjoint (arm i) (M.rect l r (t-2*p) t)
  freeBot : ∀ ⦃i⦄, i < 2*q → Disjoint (arm i) (M.rect l r b (b+2*p))
  start : ∀ ⦃i⦄, i < 2*q → Touch G (M.cell (upper.pos i) t) (arm i)
  down : ∀ ⦃i⦄, i < q → Touch G (arm (2*i)) (M.cell (lower.pos (2*i+1)) b)
  up : ∀ ⦃i⦄, i < q → Touch G (arm (2*i+1)) (M.cell (lower.pos (2*i)) b)

namespace Crossings

variable (C : Crossings M p q)

/-- Copy the two bands with the central seam between them. -/
def base (i y : ℕ) := if y ≤ 2*p then C.upper.bag M i (C.t-2*p+y)
  else C.lower.bag M i (C.b+(y-(2*p+1)))

private theorem top (i) : C.base i (2*p) = C.upper.bag M i C.t := by
  simp only [base,le_refl,↓reduceIte,Nat.sub_add_cancel C.room]

private theorem bot (i) : C.base i (2*p+1) = C.lower.bag M i C.b := by
  rw [base,ite_eq_right (by omega),Nat.sub_self,Nat.add_zero]

private theorem connected (hi : i < 2*q) (hy : y ≤ 4*p+1) :
    (G.induce (C.base i y)).Connected := by
  have := C.gap
  have := C.height
  have := C.room
  by_cases high : y ≤ 2*p
  · rw [base,ite_eq_left high]
    exact C.upper.conn M C.width hi (by omega)
  rw [base,ite_eq_right high]
  exact C.lower.conn M C.width hi (by omega)

private theorem free (hi : i < 2*q) (hj : j < 2*q) (hy : y ≤ 4*p+1) :
    Disjoint (C.arm i) (C.base j y) := by
  have := C.room
  unfold base
  split
  · exact (C.freeTop hi).mono_right (C.upper.sub M hj (by omega) (by omega))
  exact (C.freeBot hi).mono_right (C.lower.sub M hj (by omega) (by omega))

private theorem apart (hi : i < 2*q) (hj : j < 2*q) (hy : y ≤ 4*p+1) (hz : z ≤ 4*p+1)
    (ne : i ≠ j ∨ y ≠ z) : Disjoint (C.base i y) (C.base j z) := by
  have := C.room
  have := C.height
  have := C.gap
  unfold base
  split_ifs
  · exact C.upper.dis M C.width hi hj (by omega) (by omega) (by omega)
  · exact M.rect_dis (lt_of_le_of_lt (C.upper.hi hi) C.width) (by omega)
      (lt_of_le_of_lt (C.lower.hi hj) C.width) (by omega) (by omega)
  · exact M.rect_dis (lt_of_le_of_lt (C.lower.hi hi) C.width) (by omega)
      (lt_of_le_of_lt (C.upper.hi hj) C.width) (by omega) (by omega)
  exact C.lower.dis M C.width hi hj (by omega) (by omega) (by omega)

private theorem horiz (hi : i+1 < 2*q) (hy : y ≤ 4*p+1) :
    Touch G (C.base i y) (C.base (i+1) y) := by
  have := C.room
  have := C.height
  have := C.gap
  unfold base
  split
  · exact C.upper.hor M C.width hi (by omega)
  exact C.lower.hor M C.width hi (by omega)

private theorem vert (hi : i < 2*q) (hy : y < 4*p+1) (ne : y ≠ 2*p) :
    Touch G (C.base i y) (C.base i (y+1)) := by
  have := C.room
  have := C.height
  have := C.gap
  unfold base
  by_cases high : y < 2*p
  · rw [ite_eq_left high.le,ite_eq_left (show y+1 ≤ 2*p by omega)]
    exact C.upper.ver M C.width hi (by omega)
  rw [ite_eq_right (show ¬ y ≤ 2*p by omega),ite_eq_right (show ¬ y+1 ≤ 2*p by omega),
    show y+1-(2*p+1) = y-(2*p+1)+1 by omega]
  exact C.lower.ver M C.width hi (by omega)

/-- The upper boundary row owns the interior of each crossing arm. -/
def bag (i y : ℕ) := C.base i y ∪ (if y = 2*p then C.arm i else ∅)

private theorem keep (i y) : C.base i y ⊆ C.bag i y := Set.subset_union_left

private theorem keep_arm (i) : C.arm i ⊆ C.bag i (2*p) := by
  rw [bag,ite_eq_left rfl]
  exact Set.subset_union_right

/-- A crossed-pair grid in the original host. -/
def grid : Bend.PairGrid G p q where
  cell := C.bag
  conn i y hi hy := by
    by_cases eq : y = 2*p
    · subst y
      have t := (C.start hi).mono (C.upper.start M i C.t) (Set.Subset.refl _)
      rw [← C.top i] at t
      rw [bag,ite_eq_left rfl]
      exact t.join (C.connected hi hy) (C.conn hi)
    rw [bag,ite_eq_right eq,Set.union_empty]
    exact C.connected hi hy
  dis i j y z hi hj hy hz ne := by
    have apart := C.apart hi hj hy hz ne
    unfold bag
    split_ifs
    · exact Set.disjoint_union_left.mpr
        ⟨Set.disjoint_union_right.mpr ⟨apart,(C.free hj hi hy).symm⟩,
         Set.disjoint_union_right.mpr ⟨C.free hi hj hz,C.dis hi hj (by omega)⟩⟩
    · rw [Set.union_empty]
      exact Set.disjoint_union_left.mpr ⟨apart,C.free hi hj hz⟩
    · rw [Set.union_empty]
      exact Set.disjoint_union_right.mpr ⟨apart,(C.free hj hi hy).symm⟩
    simpa only [Set.union_empty] using apart
  horiz i y hi hy := (C.horiz hi hy).mono (C.keep _ _) (C.keep _ _)
  vert i y hi hy ne := (C.vert hi hy ne).mono (C.keep _ _) (C.keep _ _)
  down i hi := by
    have sub := C.keep (2*i+1) (2*p+1)
    rw [C.bot] at sub
    exact (C.down hi).mono (C.keep_arm _) ((C.lower.start M _ _).trans sub)
  up i hi := by
    have sub := C.keep (2*i) (2*p+1)
    rw [C.bot] at sub
    exact (C.up hi).symm.mono ((C.lower.start M _ _).trans sub) (C.keep_arm _)

include C in
theorem clique (large : Bend.PairGrid.needed p ≤ q) :
    Problem.Minor (completeGraph (Fin p)) G := C.grid.clique large

#print axioms grid
#print axioms clique

end Crossings
end GNRS.Flat.Mesh
