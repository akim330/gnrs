module

public import Proofs.Combinatorics.GNRSExtractingFirst
public import Proofs.Combinatorics.GNRSSurgeryShapeStages

/-!
# The first stage of a surgery

A turbulent cell contains a strip with any prescribed number of bars and
spare columns. The number of deleted vertices depends only on the
excluded biclique. The numbers of rows and columns needed, and the order
of the crooked transaction, are given by explicit formulas.

The whole system is compressed at the same time. No other cell changes.
-/

@[expose] public section

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph Disc Column Depth Depth.Surface Round Flat Steiner Bend Strip

universe u

/-- S1 for all values of the excluded biclique and of the spare depth. -/
theorem extracting (t s : ℕ) : Extracting.{u} t s := by
  intro k room c₀ e₀
  -- Long enough for a row of either type, with room at both ends.
  let K₀ := (guardedWidth (t+t) (k false)+1+2*room false-1)*
    (guardedWidth (t+t) (k true)+1+2*room true-1)+4
  let b := 2*K₀+2
  let c := 2*Mesh.jumpCost (t+t)+9+c₀
  let q₀ := 6*(t+t)+3
  refine ⟨2*K₀+2,b+c+q₀+e₀+s+3,K₀,2*Mesh.jumpCost (t+t),Nat.le_add_left _ _,?_⟩
  intro V _ G S Z q m f cell net A i n d a site hn hd turbulent
  obtain ⟨D,u,l,o,far⟩ := turbulent
  have ok := site.faith i
  -- The outermost usable row is the last row of the search.
  obtain ⟨p,hp⟩ : ∃ p, d-1 = b+c+p+1 := ⟨d-1-(b+c+1),by omega⟩
  have hq : q₀ ≤ p := by omega
  have last : d-1 ≤ d := Nat.sub_le _ _
  generalize d-1 = r at l o far hp last
  subst hp
  obtain ⟨rev,h,W,K,v,small,⟨x⟩⟩ := a.first_strip u o
    (fun x y e => (ok x e.2.1 y e.2.2 e.1).2.1) (internal_no ok site.no) k room
    (Nat.le_add_left 4 _) (Nat.lt_add_of_pos_right (by omega)) le_rfl hn
    (Nat.le_add_right _ _) hq last far
  -- Patterns are read at a later row, with s further rows outside.
  obtain ⟨g,w⟩ := u.nest.orient (b+c+e₀) (by omega) (by omega)
  refine ⟨rev,D,b+c,b+c+e₀,h,g,W,K,_,small,⟨site,by omega,le_rfl,by omega,u,v,w,
    x.trim.base site.sys site.faith site.no site.clean ?_⟩,⟨x⟩⟩
  -- The bare rim of the cell lies in the core of every row.
  exact (u.layer (b+c) (by omega) (by omega) h).1.swap.inside.trans x.core

end GNRS.Tiles
