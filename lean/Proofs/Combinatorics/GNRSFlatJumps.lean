import Proofs.Combinatorics.GNRSFlatSkip

/-!
# Coordinates of disjoint jumps

Keep the mesh coordinates of the two ends of every jump. The first
columns are well separated. The second columns and rows may repeat,
including arbitrarily many ends in one mesh cell.
-/

namespace GNRS.Flat.Mesh
open SimpleGraph Disc

variable {V ι α : Type*} {G : SimpleGraph V} {w h p a b : ℕ} {M : Mesh G w h}
  {W : Windows M.marks ι} {P : Finset (W.Arc G)} {F : Frame w h p}

/-- From column x and row y in the core to column u and row v outside
the buffer. -/
structure Jumps (M : Mesh G w h) (p a b : ℕ) (α : Type*) where
  x : α → ℕ
  y : α → ℕ
  u : α → ℕ
  v : α → ℕ
  head : α → V
  tail : α → V
  path : α → Set V
  start : ∀ i, head i ∈ M.cell (x i) (y i)
  finish : ∀ i, tail i ∈ M.cell (u i) (v i)
  first : ∀ i, head i ∈ path i
  last : ∀ i, tail i ∈ path i
  conn : ∀ i, (G.induce (path i)).Connected
  pure : ∀ i z, z ∈ path i → z ∈ M.marks → z = head i ∨ z = tail i
  dis : ∀ i j, i ≠ j → Disjoint (path i) (path j)
  valid : ∀ i, x i < w ∧ y i < h ∧ u i < w ∧ v i < h
  room_top : 4*p+2 ≤ a
  room_bot : b+4*p+2 < h
  height : ∀ i, a ≤ y i ∧ y i ≤ b
  spacing : ∀ i j, i ≠ j → x i+2 ≤ x j ∨ x j+2 ≤ x i
  buffer : ∀ i, a ≤ v i+2*p+1 → v i ≤ b+2*p+1 → x i+2 ≤ u i ∨ u i+2 ≤ x i

/-- Transfer any packing to these data, using the packed paths as
the index type. -/
theorem Aligned.jumps (A : M.Aligned W p a b) (pack : Windows.Packed P) :
    Nonempty (Jumps M p a b P) := by
  have first (i : P) : i.val.x ∈ M.marks := W.marked _ i.val.jump.start
  have last (i : P) : i.val.y ∈ M.marks := i.val.jump.finish
  unfold marks at first last
  change ∀ i : P, ∃ x < w, ∃ y < h, i.val.x ∈ M.cell x y at first
  change ∀ i : P, ∃ x < w, ∃ y < h, i.val.y ∈ M.cell x y at last
  choose x xw y yh left using first
  choose u uw v vh right using last
  have pair (i j : P) (ne : i ≠ j) :=
    pack i.property j.property (show i.val ≠ j.val from fun e => ne (Subtype.ext e))
  exact ⟨⟨x,y,u,v,fun i => i.val.x,fun i => i.val.y,fun i => i.val.carrier,
    left,right,fun i => i.val.jump.left,fun i => i.val.jump.right,
    fun i => i.val.jump.conn,fun i => i.val.jump.pure,fun i j e => (pair i j e).2,
    fun i => ⟨xw i,yh i,uw i,vh i⟩,A.room_top,A.room_bot,
    fun i => A.height i.val.jump.start (xw i) (yh i) (left i),
    fun i j e => A.spacing (pair i j e).1 i.val.jump.start j.val.jump.start
      (xw i) (yh i) (xw j) (yh j) (left i) (left j),
    fun i => A.buffer i.val.jump.start i.val.jump.far
      (xw i) (yh i) (uw i) (vh i) (left i) (right i)⟩⟩

namespace Jumps

variable (J : Jumps M p a b α)

theorem x_inj : Function.Injective J.x := by
  intro i j h
  by_contra ne
  have := J.spacing i j ne
  omega

theorem tail_inj : Function.Injective J.tail := by
  intro i j h
  by_contra ne
  exact Set.disjoint_left.mp (J.dis i j ne) (J.last i) (h.symm ▸ J.last j)

/-- If the two ends can be used directly in the working grid, the
left end need not be the prescribed core end. -/
def direct (F : Frame w h p) (i : α)
    (cols : F.l ≤ min (J.x i) (J.u i) ∧ max (J.x i) (J.u i) ≤ F.r)
    (middle : F.t < J.y i ∧ J.y i < F.b ∧ F.t < J.v i ∧ J.v i < F.b)
    (apart : J.x i+2 ≤ J.u i ∨ J.u i+2 ≤ J.x i) : Skip M F where
  l := min (J.x i) (J.u i)
  r := max (J.x i) (J.u i)
  y := if J.x i < J.u i then J.y i else J.v i
  z := if J.x i < J.u i then J.v i else J.y i
  span := by omega
  rows := by split <;> omega
  jump := J.path i
  conn := J.conn i
  first := by
    split
    next lt => rw [min_eq_left lt.le]; exact ⟨_,J.start i,J.first i⟩
    next ge => rw [min_eq_right (le_of_not_gt ge)]; exact ⟨_,J.finish i,J.last i⟩
  last := by
    split
    next lt => rw [max_eq_right lt.le]; exact ⟨_,J.finish i,J.last i⟩
    next ge => rw [max_eq_left (le_of_not_gt ge)]; exact ⟨_,J.start i,J.first i⟩
  clear z c r hz mem _ cr _ rb := by
    have cw := lt_of_le_of_lt cr F.width
    have rh := lt_of_le_of_lt rb F.height
    obtain ⟨xw,yh,uw,vh⟩ := J.valid i
    rcases J.pure i z hz (M.marked cw rh mem) with eq | eq
    · subst z
      have := M.unique cw rh xw yh mem (J.start i)
      split <;> omega
    subst z
    have := M.unique cw rh uw vh mem (J.finish i)
    split <;> omega

#print axioms Aligned.jumps
#print axioms direct

end Jumps
end GNRS.Flat.Mesh
