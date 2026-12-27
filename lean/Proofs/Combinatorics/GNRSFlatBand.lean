module

public import Proofs.Combinatorics.GNRSFlatRect

/-!
# A rectangular annulus is connected

The four strips comprising the difference of two nested rectangles
are joined at the outer corners. The same argument applies to a
one-cell-thick ring.
-/

@[expose] public section

namespace GNRS.Flat.Mesh
open SimpleGraph Disc

variable {V : Type*} {G : SimpleGraph V} {w h : ℕ} (M : Mesh G w h)
  {l r t b L R T B : ℕ}

theorem band_conn (rw : r < w) (bh : b < h) (lL : l < L) (LR : L ≤ R) (Rr : R < r)
    (tT : t < T) (TB : T ≤ B) (Bb : B < b) :
    (G.induce (M.rect l r t b \ M.rect L R T B)).Connected := by
  let up := M.rect l r t (T-1)
  let down := M.rect l r (B+1) b
  let west := M.rect l (L-1) t b
  let east := M.rect (R+1) r t b
  have covers : M.rect l r t b \ M.rect L R T B = up ∪ west ∪ down ∪ east := by
    ext v
    constructor
    · rintro ⟨⟨x,y,lx,xr,ty,yb,cell⟩,off⟩
      by_cases a : y < T
      · exact .inl (.inl (.inl (M.sub_rect lx xr ty (by omega) cell)))
      by_cases c : x < L
      · exact .inl (.inl (.inr (M.sub_rect lx (by omega) ty yb cell)))
      by_cases d : B < y
      · exact .inl (.inr (M.sub_rect lx xr d yb cell))
      by_cases e : R < x
      · exact .inr (M.sub_rect e xr ty yb cell)
      exact (off (M.sub_rect (by omega) (by omega) (by omega) (by omega) cell)).elim
    intro hv
    have sub : up ∪ west ∪ down ∪ east ⊆ M.rect l r t b :=
      Set.union_subset (Set.union_subset (Set.union_subset
        (M.rect_mono le_rfl le_rfl le_rfl (by omega))
        (M.rect_mono le_rfl (by omega) le_rfl le_rfl))
        (M.rect_mono le_rfl le_rfl (by omega) le_rfl))
        (M.rect_mono (by omega) le_rfl le_rfl le_rfl)
    have dis : Disjoint (up ∪ west ∪ down ∪ east) (M.rect L R T B) := by
      simp only [Set.disjoint_union_left]
      unfold up west down east
      exact ⟨⟨⟨M.rect_dis rw (by omega) (by omega) (by omega) (by omega),
        M.rect_dis (by omega) bh (by omega) (by omega) (by omega)⟩,
        M.rect_dis rw bh (by omega) (by omega) (by omega)⟩,
        M.rect_dis rw bh (by omega) (by omega) (by omega)⟩
    exact ⟨sub hv,Set.disjoint_left.mp dis hv⟩
  rw [covers]
  have a : (G.induce up).Connected := M.rect_conn (by omega) rw (by omega) (by omega)
  have c : (G.induce west).Connected := M.rect_conn (by omega) (by omega) (by omega) bh
  have d : (G.induce down).Connected := M.rect_conn (by omega) rw (by omega) bh
  have e : (G.induce east).Connected := M.rect_conn (by omega) rw (by omega) bh
  obtain ⟨x,hx⟩ := Disc.inhabited (M.conn (x := l) (y := t) (by omega) (by omega))
  obtain ⟨y,hy⟩ := Disc.inhabited (M.conn (x := l) (y := b) (by omega) bh)
  obtain ⟨z,hz⟩ := Disc.inhabited (M.conn rw bh)
  have ac := induce_union_connected a.preconnected c.preconnected
    ⟨x,M.sub_rect le_rfl (by omega) le_rfl (by omega) hx,
      M.sub_rect le_rfl (by omega) le_rfl (by omega) hx⟩
  have acd := induce_union_connected ac.preconnected d.preconnected
    ⟨y,.inr (M.sub_rect le_rfl (by omega) (by omega) le_rfl hy),
      M.sub_rect le_rfl (by omega) (by omega) le_rfl hy⟩
  exact induce_union_connected acd.preconnected e.preconnected
    ⟨z,.inr (M.sub_rect (by omega) le_rfl (by omega) le_rfl hz),
      M.sub_rect (by omega) le_rfl (by omega) le_rfl hz⟩

end GNRS.Flat.Mesh
