import Proofs.Combinatorics.GNRSFlatMesh

/-!
# Rectangles in a grid of connected cells

An inclusive coordinate rectangle is interpreted as the union of
its branch sets. This convention covers single cells and horizontal
or vertical segments without separate endpoint cases.
-/

namespace GNRS.Flat.Mesh
open SimpleGraph Disc

variable {V : Type*} {G : SimpleGraph V} {w h : ℕ} (M : Mesh G w h)
  {l r t b l' r' t' b' x y : ℕ} {U : Set V}

/-- Inclusive column interval [l,r] and row interval [t,b]. -/
def rect (l r t b : ℕ) :=
  {v | ∃ x y, l ≤ x ∧ x ≤ r ∧ t ≤ y ∧ y ≤ b ∧ v ∈ M.cell x y}

theorem sub_rect (lx : l ≤ x) (xr : x ≤ r) (ty : t ≤ y) (yb : y ≤ b) :
    M.cell x y ⊆ M.rect l r t b := fun _ mem => ⟨x,y,lx,xr,ty,yb,mem⟩

theorem rect_mono (a : l' ≤ l) (c : r ≤ r') (d : t' ≤ t) (e : b ≤ b') :
    M.rect l r t b ⊆ M.rect l' r' t' b' := by
  rintro v ⟨x,y,lx,xr,ty,yb,m⟩
  exact ⟨x,y,a.trans lx,xr.trans c,d.trans ty,yb.trans e,m⟩

theorem rect_marks (rw : r < w) (bh : b < h) : M.rect l r t b ⊆ M.marks := by
  rintro v ⟨x,y,_,xr,_,yb,m⟩
  exact M.marked (lt_of_le_of_lt xr rw) (lt_of_le_of_lt yb bh) m

theorem rect_dis (rw : r < w) (bh : b < h) (rw' : r' < w) (bh' : b' < h)
    (sep : r < l' ∨ r' < l ∨ b < t' ∨ b' < t) :
    Disjoint (M.rect l r t b) (M.rect l' r' t' b') := by
  apply Set.disjoint_left.mpr
  rintro z ⟨x,y,lx,xr,ty,yb,m⟩ ⟨u,v,lu,ur,tv,vb,n⟩
  have eq := M.unique (by omega) (by omega) (by omega) (by omega) m n
  omega

theorem rect_avoid (rw : r < w) (bh : b < h) (xw : x < w) (yh : y < h)
    (off : x < l ∨ r < x ∨ y < t ∨ b < y) :
    Disjoint (M.rect l r t b) (M.cell x y) :=
  (M.rect_dis rw bh xw yh (l' := x) (t' := y) (by omega)).mono_right
    (M.sub_rect le_rfl le_rfl le_rfl le_rfl)

private theorem advance {X Y : Set V} {a : V} (current : ∀ z ∈ X, Via G U a z)
    (more : Y ⊆ U) (conn : (G.induce Y).Connected) (edge : Touch G X Y) :
    ∀ z ∈ Y, Via G U a z := by
  obtain ⟨x,hx,y,hy,e⟩ := edge
  exact fun z hz => ((current x hx).step (more hy) e).trans (Via.along conn more hy hz)

/-- Walk along the first row and then down the destination column. -/
theorem rect_conn (lr : l ≤ r) (rw : r < w) (tb : t ≤ b) (bh : b < h) :
    (G.induce (M.rect l r t b)).Connected := by
  have start := M.conn (x := l) (y := t) (by omega) (by omega)
  obtain ⟨a,ha⟩ := Disc.inhabited start
  have first : M.cell l t ⊆ M.rect l r t b := M.sub_rect le_rfl lr le_rfl tb
  let reach (x y) := ∀ z ∈ M.cell x y, Via G (M.rect l r t b) a z
  have across (x) (lx : l ≤ x) (xr : x ≤ r) : reach x t := by
    induction x, lx using Nat.le_induction with
    | base => exact fun _ hv => Via.along start first ha hv
    | succ x lx ih =>
      exact advance (ih (by omega)) (M.sub_rect (by omega) xr le_rfl tb)
        (M.conn (by omega) (by omega)) (M.hor (by omega) (by omega))
  have down (x y) (lx : l ≤ x) (xr : x ≤ r) (ty : t ≤ y) (yb : y ≤ b) : reach x y := by
    induction y, ty using Nat.le_induction with
    | base => exact across x lx xr
    | succ y ty ih =>
      exact advance (ih (by omega)) (M.sub_rect lx xr (by omega) yb)
        (M.conn (by omega) (by omega)) (M.ver (by omega) (by omega))
  apply Via.gather (first ha)
  rintro v ⟨x,y,lx,xr,ty,yb,m⟩
  exact down x y lx xr ty yb v m

#print axioms rect_conn
#print axioms rect_dis

end GNRS.Flat.Mesh
