module

public import Proofs.Combinatorics.GNRSFlatContact
public import Proofs.Combinatorics.GNRSFlatRect

/-!
# Four disjoint routes from an interior cell

Partition the rectangle except for the cell into four rectangles
around it, each containing one corner. Each touches the omitted
cell. If that cell had been discarded in its entirety, its component
would have distinct neighbors in the four disjoint rectangles.
-/

@[expose] public section

namespace GNRS.Flat.Mesh
open SimpleGraph Disc Set

variable {V : Type*} [Finite V] {G : SimpleGraph V} {w h : ℕ} (M : Mesh G w h)
  {l r t b x y : ℕ} {H K : Set V}

/-- Every internal cell contributes a retained vertex. No assumption
on connectivity after removing vertices of the cell is needed. -/
theorem kept (rw : r < w) (bh : b < h) (lx : l < x) (xr : x < r)
    (ty : t < y) (yb : y < b) (sub : M.rect l r t b ⊆ H) (small : Small G H K)
    (nw : (M.cell l t ∩ K).Nonempty) (ne : (M.cell r t ∩ K).Nonempty)
    (se : (M.cell r b ∩ K).Nonempty) (sw : (M.cell l b ∩ K).Nonempty) :
    (M.cell x y ∩ K).Nonempty := by
  by_contra empty
  have xw := xr.trans rw
  have yh := yb.trans bh
  have conn := M.conn xw yh
  obtain ⟨z,hz⟩ := Disc.inhabited conn
  have in_cell : M.cell x y ⊆ H := (M.sub_rect lx.le xr.le ty.le yb.le).trans sub
  have off : M.cell x y ⊆ H \ K := fun u hu => ⟨in_cell hu,fun h => empty ⟨u,hu,h⟩⟩
  let P := part G (H \ K) z
  have start : M.cell x y ⊆ P := fun _ h => Via.along conn off hz h
  let A := M.rect l (x-1) t y
  let B := M.rect x r t (y-1)
  let C := M.rect (x+1) r y b
  let D := M.rect l x (y+1) b
  have a : (A ∩ ports G K P).Nonempty := by
    have left := M.hor (x := x-1) (by omega) yh
    rw [Nat.sub_add_cancel (show 1 ≤ x by omega)] at left
    obtain ⟨u,hu,ku⟩ := nw
    exact touch_contact ((M.rect_mono le_rfl (by omega) le_rfl yb.le).trans sub)
      (M.rect_conn (by omega) (by omega) ty.le yh)
      ⟨u,M.sub_rect le_rfl (by omega) le_rfl ty.le hu,ku⟩
      (left.symm.mono start (M.sub_rect (by omega) le_rfl ty.le le_rfl))
  have b' : (B ∩ ports G K P).Nonempty := by
    have up := M.ver (y := y-1) xw (by omega)
    rw [Nat.sub_add_cancel (show 1 ≤ y by omega)] at up
    obtain ⟨u,hu,ku⟩ := ne
    exact touch_contact ((M.rect_mono lx.le le_rfl le_rfl (by omega)).trans sub)
      (M.rect_conn xr.le rw (by omega) (by omega))
      ⟨u,M.sub_rect xr.le le_rfl le_rfl (by omega) hu,ku⟩
      (up.symm.mono start (M.sub_rect le_rfl xr.le (by omega) le_rfl))
  have c : (C ∩ ports G K P).Nonempty := by
    obtain ⟨u,hu,ku⟩ := se
    exact touch_contact ((M.rect_mono (by omega) le_rfl ty.le le_rfl).trans sub)
      (M.rect_conn xr rw yb.le bh)
      ⟨u,M.sub_rect xr le_rfl yb.le le_rfl hu,ku⟩
      ((M.hor (by omega) yh).mono start (M.sub_rect le_rfl xr le_rfl yb.le))
  have d : (D ∩ ports G K P).Nonempty := by
    obtain ⟨u,hu,ku⟩ := sw
    exact touch_contact ((M.rect_mono le_rfl xr.le (by omega) le_rfl).trans sub)
      (M.rect_conn lx.le xw yb bh)
      ⟨u,M.sub_rect le_rfl lx.le yb le_rfl hu,ku⟩
      ((M.ver xw (by omega)).mono start (M.sub_rect lx.le le_rfl le_rfl yb))
  apply four_contacts small (off hz) a b' c d
  all_goals
    dsimp only [A,B,C,D]
    exact M.rect_dis (by omega) (by omega) (by omega) (by omega) (by omega)

end GNRS.Flat.Mesh
