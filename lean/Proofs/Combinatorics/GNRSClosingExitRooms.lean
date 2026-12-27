import Proofs.Combinatorics.GNRSSurgeryShapeHalves
import Proofs.Combinatorics.GNRSLiftInside

/-!
# Two disjoint cells of a twin state

`Rooms` is the part of `Halves` which is used to build the new system.
It does not say how a deleted vertex is attached. It may therefore be
used again after deleting more vertices.

The columns of one cell never enter the other cell. A column can only
leave its own cell through the surface. If it entered the other cell it
would do so at the other bare rim, which belongs to the other ring.
-/

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph Disc Column Depth Depth.Surface Round Flat Steiner Bend Strip

universe u
variable {V : Type u} [Fintype V]
variable {E : SimpleGraph V} {T Z S : Set V} {q m n d : ℕ} {f : Fin q → List V} {i : Fin q}
  {a : Active E T Z (f i) n d} {A : Surface S (Set.range f) m}
  {D : Column.Rotation a.P} {c e : ℕ}
  {h : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel c).rim}
  {g : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel e).rim}
  {W K : Set V} {ℓ n₁ d₁ : ℕ}

/-- The separated state without any information on the attachments of
the deleted vertices X. -/
structure Rooms (tw : Twin a A h g W K ℓ n₁ d₁) (X : Set V) (n₂ d₂ : ℕ) where
  paid : X ⊆ tw.T₂
  off : ∀ j, Disjoint X (nodes (tw.r j))
  C : Fin 2 → Set V
  sub : ∀ j, C j ⊆ tw.T₂ \ X
  apart : Disjoint (C 0) (C 1)
  cover : tw.T₂ ⊆ C 0 ∪ C 1 ∪ (Z ∪ W ∪ X)
  cut : ∀ x ∈ C 0, ∀ y ∈ C 1, ¬ tw.E₂.Adj x y
  cols : Fin 2 → ℕ
  deep : Fin 2 → ℕ
  act : ∀ j, Active tw.E₂ (C j) (Z ∪ W ∪ X) (tw.r j) (cols j) (deep j)
  many : ∀ j, n₂ ≤ cols j
  depth : ∀ j, d₂ ≤ deep j
  pick : ∀ j, Fin (cols j) → Fin (tw.cols j)
  inc : ∀ j, StrictMono (pick j)
  base : Fin 2 → ℕ
  later : ∀ j, tw.base j ≤ base j
  inner : ∀ j, base j + deep j ≤ tw.base j + tw.deep j
  place : ∀ j, Inside a (act j) (tw.col j ∘ pick j) (base j) e (pressed E T W K) K g
  blocks : ∀ j, ∀ i < deep j, ∀ x,
    nodes ((a.U.wheel (base j+i)).block (tw.col j (pick j x))) ⊆ nodes ((act j).U.wheel i).rim
  clear : ∀ j x, Disjoint X (a.U.privatePath (base j+1) e (tw.col j (pick j x)))

/-- Forget the attachments. -/
def Halves.rooms {tw : Twin a A h g W K ℓ n₁ d₁} {X : Set V} {n₂ d₂ : ℕ}
    (v : Halves tw X n₂ d₂) : Rooms tw X n₂ d₂ where
  paid := v.paid
  off := v.off
  C := v.C
  sub := v.sub
  apart := v.apart
  cover := v.cover
  cut := v.cut
  cols := v.cols
  deep := v.deep
  act := v.act
  many := v.many
  depth := v.depth
  pick := v.pick
  inc := v.inc
  base := v.base
  later := v.later
  inner := v.inner
  place := v.place
  blocks := v.blocks
  clear := v.clear

omit [Fintype V] in
/-- The bare rim lies in its ring. -/
theorem Active.bare {E' : SimpleGraph V} {T' Z' : Set V} {M : List V}
    {n' d' : ℕ} (b : Active E' T' Z' M n' d') : nodes M ⊆ b.K := b.ring.swap.inside

omit [Fintype V] in
/-- Every vertex of a column lies in the protected ring. -/
theorem Active.arm_ring {E' : SimpleGraph V} {T' Z' : Set V} {M : List V} {n' d' : ℕ}
    (b : Active E' T' Z' M n' d') {r s : ℕ} (rs : r < s) (sd : s ≤ d') (x : Fin n') :
    b.U.privatePath r s x ⊆ b.K := by
  intro z hz
  obtain ⟨w,hw,ew⟩ := b.U.enter rs sd x
  have nt : Nontrivial (b.U.privatePath r s x) :=
    ⟨⟨_,.inl rfl⟩,⟨w,.inr hw⟩,fun q => ew.ne (congrArg Subtype.val q)⟩
  obtain ⟨w',e'⟩ :=
    (b.U.private_conn rs sd x).preconnected.exists_adj_of_nontrivial ⟨z,hz⟩
  exact b.casing.ends e'

namespace Twin
variable (tw : Twin a A h g W K ℓ n₁ d₁)

/-- A surface vertex of the common society lies on one of the two rims. -/
theorem surface {x : V} (s : x ∈ tw.S') (t : x ∈ tw.T₂) : ∃ j, x ∈ nodes (tw.r j) := by
  obtain ⟨_,⟨j,rfl⟩,m⟩ := tw.window.meet.subset ⟨s,t⟩
  exact ⟨j,m⟩

theorem rim_surface (j : Fin 2) : nodes (tw.r j) ⊆ tw.S' ∩ tw.T₂ :=
  fun _ m => tw.window.meet.superset ⟨_,⟨j,rfl⟩,m⟩

/-- Different rings are disjoint, for either order of the two indices. -/
theorem rings {j k : Fin 2} (ne : j ≠ k) : Disjoint (tw.act j).K (tw.act k).K := by
  fin_cases j <;> fin_cases k
  · exact (ne rfl).elim
  · exact tw.dis
  · exact tw.dis.symm
  exact (ne rfl).elim

theorem society_kept : tw.T₂ ⊆ K := tw.step.sub

end Twin

namespace Rooms
variable {tw : Twin a A h g W K ℓ n₁ d₁} {X : Set V} {n₂ d₂ : ℕ} (v : Rooms tw X n₂ d₂)

theorem rooms_apart {j k : Fin 2} (ne : j ≠ k) : Disjoint (v.C j) (v.C k) := by
  fin_cases j <;> fin_cases k
  · exact (ne rfl).elim
  · exact v.apart
  · exact v.apart.symm
  exact (ne rfl).elim

/-- The two cells are joined by no edge. -/
theorem no_edge {j k : Fin 2} (ne : j ≠ k) {x y : V} (hx : x ∈ v.C j) (hy : y ∈ v.C k) :
    ¬ tw.E₂.Adj x y := by
  fin_cases j <;> fin_cases k
  · exact (ne rfl).elim
  · exact v.cut x hx y hy
  · exact fun e => v.cut y hy x hx e.symm
  exact (ne rfl).elim

/-- Each cell meets the surface exactly in its bare rim. -/
theorem meet (j : Fin 2) : tw.S' ∩ v.C j = nodes (tw.r j) := by
  apply Set.Subset.antisymm
  · rintro x ⟨s,m⟩
    obtain ⟨k,r⟩ := tw.surface s (v.sub j m).1
    by_cases eq : k = j
    · exact eq ▸ r
    exact (Set.disjoint_left.mp (v.rooms_apart eq) ((v.act k).sub ((v.act k).bare r)) m).elim
  exact fun x m => ⟨(tw.rim_surface j m).1,(v.act j).sub ((v.act j).bare m)⟩

/-- A live vertex of the common society belongs to a cell. -/
theorem home {x : V} (t : x ∈ tw.T₂) (off : x ∉ Z ∪ W ∪ X) : ∃ j, x ∈ v.C j := by
  rcases v.cover t with (m | m) | m
  · exact ⟨0,m⟩
  · exact ⟨1,m⟩
  exact (off m).elim

/-- An edge of the parent between kept vertices cannot leave a cell to a
live vertex, except at the bare rim. -/
theorem step_cell {j : Fin 2} {x y : V} (hx : x ∈ v.C j) (hy : y ∈ K)
    (off : y ∉ Z ∪ W ∪ X) (e : (internal E T).Adj x y) :
    x ∈ nodes (tw.r j) ∨ y ∈ v.C j := by
  have hk := tw.society_kept (v.sub j hx).1
  rcases tw.step.edges x ⟨hk,id⟩ y ⟨hy,id⟩ (tw.trim.edge hk hy e.1) with s | ⟨_,t,e'⟩
  · exact .inl ((v.meet j).subset ⟨tw.surf.first s,hx⟩)
  obtain ⟨k,m⟩ := v.home t off
  by_cases eq : j = k
  · exact .inr (eq ▸ m)
  exact (v.no_edge eq hx m e').elim

/-- The columns in use avoid all deleted and exceptional vertices. -/
theorem column_live (ed : e ≤ d) {j : Fin 2} (pos : 1 < v.deep j) (x : Fin (v.cols j)) :
    Disjoint (a.U.privatePath (v.base j+1) e (tw.col j (v.pick j x))) (Z ∪ W ∪ X) := by
  have room := (v.place j).room
  refine Set.disjoint_union_right.mpr ⟨Set.disjoint_union_right.mpr ⟨?_,?_⟩,(v.clear j x).symm⟩
  · exact a.casing.clean.mono_left (a.arm_ring (by omega) ed _)
  exact tw.trim.off.mono_left ((v.place j).columns x)

/-- The columns of one cell miss the other cell. -/
theorem column_miss (ed : e ≤ d) {j k : Fin 2} (pos : 1 < v.deep j) (ne : j ≠ k)
    (x : Fin (v.cols j)) :
    Disjoint (a.U.privatePath (v.base j+1) e (tw.col j (v.pick j x))) (v.C k) := by
  have room := (v.place j).room
  have later := v.later j
  have inner := v.inner j
  apply Set.disjoint_left.mpr
  intro y hy hk
  have conn := a.arm_conn (show v.base j+1 < e by omega) ed (tw.col j (v.pick j x))
  have kept := (v.place j).columns x
  have live := Set.disjoint_left.mp (v.column_live ed pos x)
  have all : a.U.privatePath (v.base j+1) e (tw.col j (v.pick j x)) ⊆ v.C k := by
    refine stay conn hy hk fun u hu uk w hw ad => ?_
    refine (v.step_cell uk (kept hw) (live hw) ad).resolve_left fun r => ?_
    -- A column vertex in the common society lies in its own ring.
    obtain ⟨D',cuts⟩ := (tw.act j).cuts
    obtain ⟨l',o'⟩ := cuts.nest.orient 1 (by omega) (by omega)
    have miss := (tw.place j).tail 1 le_rfl (by omega) D' l' o' (v.pick j x)
    have col := private_mono a.U (show tw.base j+1 ≤ v.base j+1 by omega) _ hu
    have core : u ∈ l'.core := by
      by_contra no
      exact Set.disjoint_left.mp miss col ⟨(v.sub k uk).1,no⟩
    exact Set.disjoint_left.mp (tw.rings ne) core.1 ((tw.act k).bare r)
  -- The first gate of the child is on the column and in its own cell.
  have first := private_first a.U (c := v.base j+1) (by omega) (by omega) ed
    (tw.col j (v.pick j x))
  have own : (v.act j).U.stop 0 x ∈ v.C j :=
    (v.act j).sub ((v.act j).arm_ring (r := 0) (s := 1) (by omega) (by omega) x (.inl rfl))
  rw [(v.place j).stop 0 (by omega) x] at own
  exact Set.disjoint_left.mp (v.rooms_apart ne) own (all first)

end Rooms

#print axioms Halves.rooms
#print axioms Active.bare
#print axioms Active.arm_ring
#print axioms Twin.surface
#print axioms Twin.rings
#print axioms Rooms.meet
#print axioms Rooms.step_cell
#print axioms Rooms.column_live
#print axioms Rooms.column_miss
end GNRS.Tiles
