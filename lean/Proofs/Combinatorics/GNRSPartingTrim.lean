module

public import Proofs.Combinatorics.GNRSPartingRing
public import Proofs.Combinatorics.GNRSSurgeryState

/-!
# Dropping the first rows of a protected cell

Take a cell a of depth d, a cut at row r, and rows r to r+q. Let C be
any part of the cell containing the closed part between row r and the
bare rim. Then C is again a cell with the same bare rim, whose channel
has the rows r+i and any columns f in cyclic order. Its near rim is the
circuit of row r. More vertices may be exceptional, as long as they miss
the closed part. The graph on C may be replaced by one with the same
edges on C.

For a deleted set Y, use a set C disjoint from Y. Then Y must miss the
whole closed part, not only its rows and columns.
-/

@[expose] public section

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph Disc Column Depth Depth.Surface Round Flat Steiner Set

universe u
variable {V : Type u} [Fintype V] {E E' : SimpleGraph V} {M : List V} {T Z C Z' : Set V}
  {n d r q m : ℕ}

namespace Active

/-- The cell a' consists of rows r, r+1, … of a, on the columns f. -/
structure Cropped (a : Active E T Z M n d) {D : Rotation a.P}
    (h : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel r).rim)
    (a' : Active E' C Z' M m q) (f : Fin m → Fin n) : Prop where
  ring : a'.K = h.core
  graph : a'.P = (h.sheet a.robust).graph
  near : a'.L = (a.U.wheel r).rim
  start : ∀ i j, a'.U.start i j = a.U.start (r+i) (f j)
  stop : ∀ i j, a'.U.stop i j = a.U.stop (r+i) (f j)
  mid : ∀ i j, a'.U.mid i j = a.U.mid (r+i) (f j)
  rims : ∀ i ≤ q, nodes (a'.U.wheel i).rim = nodes (a.U.wheel (r+i)).rim
  blocks : ∀ i ≤ q, ∀ j, nodes ((a.U.wheel (r+i)).block (f j)) ⊆ nodes ((a'.U.wheel i).block j)

/-- Drop the rows before r, keep q later intervals and the columns f. -/
theorem crop (a : Active E T Z M n d) {D : Rotation a.P} (b : a.Cuts D)
    {h : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel r).rim} (o : Oriented a.U r h)
    (hr : 1 ≤ r) (hq : 1 ≤ q) (room : r+q ≤ d) (hm : 4 ≤ m) {f : Fin m → Fin n}
    (cyc : ∃ v, StrictMono (Bend.clock v ∘ f)) (keep : h.core ⊆ C) (sub : C ⊆ T)
    (more : Z ⊆ Z') (clean : Disjoint h.core Z')
    (same : ∀ x ∈ C, ∀ y ∈ C, E'.Adj x y ↔ E.Adj x y) :
    ∃ a' : Active E' C Z' M m q, a.Cropped h a' f := by
  obtain ⟨U,start,stop,mid,rims,blocks⟩ :=
    (o.sheet_available b.nest a.robust hr room).selected hm cyc
  obtain ⟨ring,two⟩ := b.layer r hr (by omega) h
  have real : (h.sheet a.robust).graph ≤ internal E' C := by
    intro x y e
    have hx := keep (ring.ends e)
    have hy := keep (ring.ends e.symm)
    exact ⟨(same x hx y hy).mpr (h.sheet_edge a.robust e).1,hx,hy⟩
  have casing : Casing (internal E' C) (h.sheet a.robust).graph Z' h.core
      (nodes (a.U.wheel r).rim) := by
    refine ⟨clean,ring.inside,?_,ring.circuit.connected,fun _ _ e => ring.ends e,
      fun _ _ _ _ e => real e,?_⟩
    · intro x hx
      obtain ⟨y,hy⟩ := Disc.inhabited ring.circuit.connected
      exact ⟨y,hy,h.core,Subset.rfl,two.1,hx,ring.inside hy⟩
    intro x y hx off hy e
    -- An edge leaving the closed part away from its near rim is an old ring edge.
    have old : a.P.Adj x y := a.casing.full hx.1 (h.near hx).2 (fun z => hy (more z))
      ⟨(same x e.2.1 y e.2.2).mp e.1,sub e.2.1,sub e.2.2⟩
    exact h.sheet_use a.robust hx (h.core_step hx off old) (.inl off) old
  exact ⟨⟨_,h.core,(a.U.wheel r).rim,U,ring,two,
    a.outer_crossing b o hr hq room mid rims,keep,real,casing⟩,
    rfl,rfl,rfl,start,stop,mid,rims,blocks⟩
end Active
end GNRS.Tiles
