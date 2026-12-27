module

public import Proofs.Combinatorics.GNRSCappingStrip
public import Proofs.Combinatorics.GNRSGluingSystem
public import Proofs.Combinatorics.GNRSTilesIndexed

/-!
# Two surfaces for a crosscap

The near surface contains the disk outside row c and the whole strip.
Its rim is the near circuit of the new ring. On it we have a system with
one new cell. The far surface contains only the disk outside row b and
the long strip. Its rim is the far circuit. The ring lies between them.
-/

@[expose] public section

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph List Disc Column Depth Depth.Surface Depth.Surface.System Round Flat Flat.Channel
open Flat.Channel.Fan Steiner Bend Strip Function

universe u

section Rims
variable {V : Type u} [Fintype V] {E : SimpleGraph V} {M : List V} {T Z W K : Set V}
  {n d c k room : ℕ} {a : Active E T Z M n d} {D : Column.Rotation a.P}
  {h : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel c).rim}

/-- The whole strip with its two flanks. -/
def Extract.whole (x : Extract a h W K false k room) : SimpleGraph V :=
  tile x.net x.rung.T (Depth.Strip.four x.rung.box.a x.rung.box.U x.rung.box.b x.rung.X
    x.rung.box.c x.rung.box.O x.rung.box.r x.rung.Y)

/-- The rim after gluing the whole strip. -/
abbrev Extract.near (x : Extract a h W K false k room) : List V := Depth.Strip.two x.rung.box.b
  ((x.A ++ x.rung.box.r :: x.rung.Y) ++ x.rung.box.a :: x.A'.reverse) x.rung.box.c
  x.rung.X.reverse

theorem Extract.near_order (x : Extract a h W K false k room) (hc : 1 ≤ c) (cd : c < d)
    (hk : 2 ≤ k) : nodes (a.U.wheel c).rim = x.rung.box.seams ∪ (nodes x.A ∪ nodes x.A') := by
  refine (rotated_nodes (x.straight hc cd hk)).trans ?_
  ext v
  simp [Depth.Strip.four,Corners.seams,Depth.segment]
  tauto

omit [Fintype V] in
theorem fronts_rim (c : Corners V) (X Y : List V) : c.fronts X Y ⊆ nodes (c.box X Y).rim := by
  intro v m
  change v ∈ nodes (Depth.Strip.four c.a c.U c.b X c.c c.O c.r Y)
  simp [Corners.fronts,Depth.segment] at m
  simp [Depth.Strip.four]
  tauto

theorem Extract.near_nodes (x : Extract a h W K false k room) : nodes x.near =
    (x.rung.box.fronts x.rung.X x.rung.Y) ∪ (nodes x.A ∪ nodes x.A') := by
  ext v
  simp [Extract.near,Depth.Strip.two,Corners.fronts,Depth.segment]
  tauto

end Rims

variable {V : Type u} [Fintype V] {G H : SimpleGraph V} {S Z W K : Set V} {q m₀ t : ℕ} {i : Fin q}
  {f : Fin q → List V} {cell : Fin q → Set V} {net : Fin q → SimpleGraph V}
  {A : Surface S (Set.range f) m₀} {n d c b k room m z δ : ℕ}
  {a : Active (net i) (cell i) Z (f i) n d} {D : Column.Rotation a.P}
  {h : Halo (internal (net i) (cell i)) Z a.K (nodes a.L) D (a.U.wheel c).rim}
  {g : Halo (internal (net i) (cell i)) Z a.K (nodes a.L) D (a.U.wheel b).rim}

/-- What remains of the cell after gluing the whole strip. -/
def Extract.remains (x : Extract a h W K false k room) : Set V :=
  survivors (K ∩ h.society) x.rung.T {x.near}

/-- The system on the near surface. -/
theorem Extract.near_system (x : Extract a h W K false k room) (u : a.Cuts D)
    (ok : Narrow G (net i) (cell i) Z) (hc : 1 ≤ c) (cd : c < d) (hk : 2 ≤ k)
    (base : Base t G S Z A cell net i W K H) :
    ∃ C : Surface (S ∪ h.core ∪ x.rung.T)
        (Set.range (revise {i} f (fun _ : Fin 1 => x.near))) (m₀+1),
      Surface.System H (Z ∪ W) C (revise {i} cell (fun _ : Fin 1 => x.remains))
        (revise {i} net (fun _ : Fin 1 => internal x.net x.remains)) ∧
      Faithful H (Z ∪ W) (revise {i} cell (fun _ : Fin 1 => x.remains))
        (revise {i} net (fun _ : Fin 1 => internal x.net x.remains)) ∧
      Supported H (unionCells (S ∪ h.core ∪ x.rung.T)
        (revise {i} cell (fun _ : Fin 1 => x.remains)) ∪ (Z ∪ W)) ∧
      ∀ v w, C.Edge v w ↔ (A.Edge v w ∨ (h.sheet a.robust).graph.Adj v w) ∨ x.whole.Adj v w := by
  obtain ⟨B,sys,faith,supp,edges⟩ := slide_row u x.trim ok hc cd h x.core base
  have rot := x.straight hc cd hk
  have seams := x.near_order hc cd hk
  have near : x.near = Depth.Strip.four x.rung.box.b x.A x.rung.box.r x.rung.Y x.rung.box.a
      x.A'.reverse x.rung.box.c x.rung.X.reverse := by
    simp [Extract.near,Depth.Strip.four,Depth.Strip.two]
  obtain ⟨_,p⟩ := x.rung.ladder.patch
  have row : Row x.whole x.rung.T x.rung.box.a x.rung.box.U x.rung.box.b x.rung.X x.rung.box.c
      x.rung.box.O.reverse.reverse x.rung.box.r x.rung.Y := by
    rw [List.reverse_reverse]
    exact Row.single p
  have win := sys.window i
  rw [update_self] at win
  have meet : (S ∪ h.core) ∩ x.rung.T =
      nodes (Depth.segment x.rung.box.a x.rung.box.U x.rung.box.b) ∪
        nodes (Depth.segment x.rung.box.r x.rung.box.O.reverse x.rung.box.c) := by
    have e : (S ∪ h.core) ∩ x.rung.T = nodes (a.U.wheel c).rim ∩ x.rung.T := by
      have := sys.meet_active (i := i) (T := x.rung.T) (by rw [update_self]; exact x.rung.sub)
      rwa [update_self] at this
    rw [e,Set.inter_comm,x.rung.meet,Crown.back_segment x.rung.box.r]
    simp [Corners.seams]
  have others : ∀ v w, Rim (others (update f i (a.U.wheel c).rim) i) v w → v ∉ x.rung.T :=
    fun v w e m => win.off v w e (x.rung.sub m)
  have order : Same (update f i (a.U.wheel c).rim i) (Depth.Strip.four x.rung.box.a
      x.rung.box.U x.rung.box.b x.A x.rung.box.r x.rung.box.O.reverse x.rung.box.c x.A') := by
    rw [update_self]; exact .inl rot
  obtain ⟨per,C,ed⟩ : Perimeters (revise {i} (update f i (a.U.wheel c).rim)
        (fun _ : Fin 1 => x.near)) ∧
      ∃ C : Surface (S ∪ h.core ∪ x.rung.T) (Set.range (revise {i} (update f i (a.U.wheel c).rim)
        (fun _ : Fin 1 => x.near))) (m₀+1),
        ∀ v w, C.Edge v w ↔ B.Edge v w ∨ x.whole.Adj v w := by
    rw [near]
    exact half_indexed B sys.orders order meet others row
  have side := x.near_nodes
  have front : x.rung.box.fronts x.rung.X x.rung.Y ⊆ x.rung.T :=
    (fronts_rim _ _ _).trans p.inside
  have seam : x.rung.box.seams ⊆ x.rung.T := x.rung.meet.symm.subset.trans Set.inter_subset_left
  have got := strip_system (i := i) sys faith base.no supp C per ed
    (by rw [update_self]; exact x.rung.sub)
    (by
      rw [update_self,side]
      rintro v ⟨m,off⟩
      rcases seams.subset m with m | m
      · exact (off (seam m)).elim
      exact .inr m)
    (by
      rw [update_self,side]
      rintro v (m | m)
      · exact .inr (front m)
      exact .inl (seams.symm.subset (.inr m)))
    (by
      rw [update_self]
      intro v p w q e
      exact .inl ⟨e,p,q⟩)
    (by
      rw [update_self,update_self,side]
      intro v p w q e
      exact .inl (x.rung.exit v p w q e))
  simp only [update_self,ed,edges] at got
  rwa [revise_update,revise_update,revise_update] at got
end GNRS.Tiles
