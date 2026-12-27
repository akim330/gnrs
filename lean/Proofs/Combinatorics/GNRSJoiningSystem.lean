module

public import Proofs.Combinatorics.GNRSJoiningState
public import Proofs.Combinatorics.GNRSJoiningNear
public import Proofs.Combinatorics.GNRSGluingReturn

/-!
# The system after the second strip

The cell is compressed a second time. The near surface absorbs both
disks and the strip. Then the ring around the strip is returned to the
cell. The surface left over consists of the disks beyond two later rows
and the prolonged middle part of the strip.
-/

@[expose] public section

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph Disc List Column Depth Depth.Surface Round Flat Steiner Bend Strip Function
  Flat.ThreeCuts.Second Flat.Channel.Fan
open Depth.Surface.System (revise)

universe u
variable {V : Type u} [Fintype V] {G H : SimpleGraph V} {S Z W K : Set V} {q m n d t : ℕ}
  {f : Fin q → List V} {cell : Fin q → Set V} {net : Fin q → SimpleGraph V} {i : Fin q}
  {A : Surface S (Set.range f) m} {a : Active (net i) (cell i) Z (f i) n d}
  {D : Column.Rotation a.P} {c e : ℕ}
  {h : Halo (internal (net i) (cell i)) Z a.K (nodes a.L) D (a.U.wheel c).rim}
  {g : Halo (internal (net i) (cell i)) Z a.K (nodes a.L) D (a.U.wheel e).rim}
  {ℓ N M : ℕ} {tw : Twin a A h g W K ℓ N M} {D₀ : Column.Rotation (tw.act 0).P}
  {D₁ : Column.Rotation (tw.act 1).P} {r c₁ q₁ k w₀ : ℕ} {b : tw.Cut 0 D₀ r c₁ q₁}
  {b' : tw.Cut 1 D₁ r c₁ q₁} {σ : b.Second b' k w₀} {w δ : ℕ}

/-- Both ends of an edge of a disk lie in the disk. -/
theorem _root_.GNRS.Flat.Halo.sheet_ends {E P : SimpleGraph V} {Y J R : Set V} {L : List V}
    {D : Column.Rotation P} (h : Halo E Y J R D L) (conn : Biconnected P J) {x y : V}
    (e : (h.sheet conn).graph.Adj x y) : x ∈ h.core ∧ y ∈ h.core :=
  ⟨(h.sheet conn).interior (h.flat.ends e.1) e,
    (h.sheet conn).interior (h.flat.ends e.1.symm) e.symm⟩

namespace Tie
variable (o : Tie tw σ w δ)
include o

/-- The near surface, which contains the far surface and the ring. -/
theorem area : tw.S' ∪ b.active.core ∪ b'.active.core ∪ σ.patch = o.shore ∪ o.loop :=
  gap_area o.o₀ o.o₁ (by omega) (by omega) o.room₀ o.room₁ o.cut o.f₀ o.f₁

/-- The near surface contains no deleted and no exceptional vertex. -/
theorem near_clean
    (live : ∀ ⦃x y⦄, (pressed (net i) (cell i) W K).Adj x y → x ∉ Z ∪ W) :
    Disjoint (tw.S' ∪ b.active.core ∪ b'.active.core ∪ σ.patch) (Z ∪ (W ∪ o.paid)) := by
  have pr := tw.joint live
  rw [← Set.union_assoc Z W]
  refine Set.disjoint_union_right.mpr ⟨?_,?_⟩ <;> rw [Set.disjoint_left]
  · rintro x (((m | m) | m) | m)
    · exact Set.disjoint_left.mp tw.clean m
    · exact Set.disjoint_left.mp b.active.flat.clean m.1
    · exact Set.disjoint_left.mp b'.active.flat.clean m.1
    obtain ⟨y,e⟩ := patch_live o.framed (tw.act 0).robust (tw.act 1).robust m
    exact live (pr.real e)
  rintro x (((m | m) | m) | m) ⟨ht,hd⟩
  · exact Set.disjoint_left.mp σ.clean hd (pr.bare b b' ⟨m,ht⟩)
  · exact Set.disjoint_left.mp σ.clean hd (.inl m)
  · exact Set.disjoint_left.mp σ.clean hd (.inr m)
  exact (σ.sub (σ.inside m)).2 hd

/-- The bare rims lie beyond the later rows of both rings. -/
theorem bare_deep (u₀ : (tw.act 0).Cuts D₀) (u₁ : (tw.act 1).Cuts D₁) :
    tw.S' ∩ tw.T₂ ⊆ o.h₀.core ∪ o.h₁.core := by
  have one := (u₀.layer (r+c₁+δ+1) (by omega) o.room₀ o.h₀).1.swap.inside
  have two := (u₁.layer (r+c₁+δ+1) (by omega) o.room₁ o.h₁).1.swap.inside
  rw [tw.window.meet]
  rintro x ⟨L,⟨j,rfl⟩,m⟩
  fin_cases j
  · exact .inl (one m)
  exact .inr (two m)

/-- The rim of the near surface consists of the fronts of the strip and
of the rest of both wheels. -/
theorem outer_front : σ.box.fronts σ.X σ.Y ⊆ nodes o.outer := by
  intro x m
  simp [Corners.fronts,Depth.segment,outer,outerRim,Depth.Strip.two] at m ⊢
  tauto

theorem outer_stay : ThreeCuts.rims (tw.act 0).U (tw.act 1).U (r+c₁) (r+c₁) \ σ.patch ⊆
    nodes o.outer := by
  have up := (σ.sides tw.dis).1
  have low := (σ.sides tw.dis).2
  rintro x ⟨m | m,off⟩
  · have m := o.same₀.vertices.subset m
    have no : x ∉ nodes (Depth.segment σ.box.a σ.box.U σ.box.b) :=
      fun p => off (up.symm.subset p).2
    simp [Depth.segment,outer,outerRim,Depth.Strip.two] at m no ⊢
    tauto
  have m := o.same₁.vertices.subset m
  have no : x ∉ nodes (Depth.segment σ.box.c σ.box.O σ.box.r) :=
    fun p => off (low.symm.subset p).1
  simp [Depth.segment,outer,outerRim,Depth.Strip.two] at m no ⊢
  tauto

theorem outer_next : nodes o.outer ⊆
    ThreeCuts.rims (tw.act 0).U (tw.act 1).U (r+c₁) (r+c₁) ∪ σ.patch := by
  obtain ⟨_,p⟩ := σ.ladder.patch
  have inside : nodes (σ.box.box σ.X σ.Y).rim ⊆ σ.patch := p.inside
  intro x m
  have m' : x ∈ nodes (σ.box.box σ.X σ.Y).rim ∨ x ∈ o.M₀ ∨ x ∈ o.M₁ := by
    change x ∈ nodes (Depth.Strip.four _ _ _ _ _ _ _ _) ∨ _
    simp [outer,outerRim,Depth.Strip.two,Depth.Strip.four] at m ⊢
    tauto
  rcases m' with m | m | m
  · exact .inr (inside m)
  · exact .inl (.inl (o.same₀.vertices.symm.subset (by simp [Depth.Strip.two,m])))
  exact .inl (.inr (o.same₁.vertices.symm.subset (by simp [Depth.Strip.two,m])))

/-- The ring uses only edges of the cell after the second compression. -/
theorem graph_real
    (live : ∀ ⦃x y⦄, (pressed (net i) (cell i) W K).Adj x y → x ∉ Z ∪ W) :
    o.graph ≤ pressed (pressed (net i) (cell i) W K) K o.paid (Paired.held K σ) := by
  have pr := tw.joint live
  -- An edge of one of the disks survives because its ends are retained.
  have keep {x y : V} (e : (internal tw.E₂ tw.T₂).Adj x y)
      (hx : x ∈ b.active.core ∪ b'.active.core) (hy : y ∈ b.active.core ∪ b'.active.core) :
      (pressed (pressed (net i) (cell i) W K) K o.paid (Paired.held K σ)).Adj x y :=
    (pr.shrink σ).edge (Paired.core_held σ pr.sub e.2.1 hx)
      (Paired.core_held σ pr.sub e.2.2 hy) (pr.real e)
  intro x y e
  rcases loop_edge o.framed o.cut o.f₀ o.f₁ e with (e | e) | ⟨hx,hy,e⟩
  · have s := b.active.sheet_ends (tw.act 0).robust e
    exact keep (b.active.sheet_edge (tw.act 0).robust e) (.inl s.1) (.inl s.2)
  · have s := b'.active.sheet_ends (tw.act 1).robust e
    exact keep (b'.active.sheet_edge (tw.act 1).robust e) (.inr s.1) (.inr s.2)
  have into := patch_sub o.framed
  exact pr.compressed_real σ ⟨into hx,σ.inside hx⟩ ⟨into hy,σ.inside hy⟩ e

/-- (P2) The system on the far surface. -/
theorem system (base : Base t G S Z A cell net i W K H)
    (live : ∀ ⦃x y⦄, (pressed (net i) (cell i) W K).Adj x y → x ∉ Z ∪ W)
    (u₀ : (tw.act 0).Cuts D₀) (u₁ : (tw.act 1).Cuts D₁) :
    ∃ (H' : SimpleGraph V)
      (B : Surface o.shore (Set.range (revise {i} f (fun _ : Fin 1 => o.bare))) (m+2)),
      S ⊆ o.shore ∧ Disjoint o.shore (Z ∪ (W ∪ o.paid)) ∧
      Surface.System H' (Z ∪ (W ∪ o.paid)) B (revise {i} cell (fun _ : Fin 1 => o.cell))
        (revise {i} net (fun _ : Fin 1 => o.net)) ∧
      Faithful H' (Z ∪ (W ∪ o.paid)) (revise {i} cell (fun _ : Fin 1 => o.cell))
        (revise {i} net (fun _ : Fin 1 => o.net)) ∧
      Supported H' (unionCells o.shore (revise {i} cell (fun _ : Fin 1 => o.cell)) ∪
        (Z ∪ (W ∪ o.paid))) ∧
      NoBiclique H' (Z ∪ (W ∪ o.paid)) t ∧ Returns G S H' o.shore (Z ∪ (W ∪ o.paid)) ∧
      o.core ∩ o.loop = nodes o.outer ∧ Disjoint o.loop (Z ∪ (W ∪ o.paid)) := by
  obtain ⟨per,B,edges⟩ := near_surface σ o.framed tw.dis tw.surf base.sys.orders tw.window
    u₀ u₁ o.same₀ o.same₁
  obtain ⟨H',B',-,sys,faith,supp,no,back,same,le⟩ := tw.near_system_inner base live σ
    (patch_sub o.framed) B per edges o.outer_front o.outer_stay o.outer_next
  obtain ⟨per',Q,far⟩ := far_surface o.framed tw.dis o.pos tw.surf base.sys.orders tw.window
    u₀ u₁ o.o₀ o.o₁ (by omega) (by omega) o.room₀ o.room₁ o.cut o.f₀ o.f₁
  have clean := o.near_clean live
  rw [o.area,Set.disjoint_union_left] at clean
  have hit : o.bare ∈ Set.range (revise {i} f (fun _ : Fin 1 => o.bare)) :=
    ⟨Retreat.placed {i} 0,Retreat.value 0⟩
  have long : 2 ≤ o.bare.length := by
    have : 3 ≤ o.bare.length := by
      have := per'.long (Retreat.placed {i} 0)
      rwa [Retreat.value] at this
    omega
  have meet : o.shore ∩ o.loop = nodes o.bare :=
    gap_meet tw.dis o.pos o.framed (o.bare_deep u₀ u₁) o.o₀ o.o₁ (by omega) (by omega)
      o.room₀ o.room₁ o.cut o.f₀ o.f₁ (Strip.listed Q hit long) o.ring.swap.inside
  have got := return_one o.area per' o.ring meet (D := Q) (B := B')
    (fun x y e => by
      rw [far]
      rcases (edges x y).mp ((same x y).mp e) with ((e | e) | e) | e
      · exact .inl (.inl (.inl (.inl e)))
      · exact (gap_edges o.framed (by omega) (by omega) o.room₀ o.room₁ o.cut o.f₀ o.f₁
          (.inl (.inl e))).imp_left (Or.imp_left (Or.imp_left .inr))
      · exact (gap_edges o.framed (by omega) (by omega) o.room₀ o.room₁ o.cut o.f₀ o.f₁
          (.inl (.inr e))).imp_left (Or.imp_left (Or.imp_left .inr))
      exact (gap_edges o.framed (by omega) (by omega) o.room₀ o.room₁ o.cut o.f₀ o.f₁
          (.inr e)).imp_left (Or.imp_left (Or.imp_left .inr)))
    sys faith supp clean.2 ((o.graph_real live).trans le)
  have more : S ⊆ o.shore := fun _ p => .inl (.inl (.inl (tw.step.old p)))
  exact ⟨H',Q,more,clean.1,got.1,got.2.1,got.2.2.1,no,
    fun _ _ _ _ le p => back le (p.restrict more),got.2.2.2,clean.2⟩

end Tie
end GNRS.Tiles
