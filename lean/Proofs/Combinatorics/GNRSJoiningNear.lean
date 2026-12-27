import Proofs.Combinatorics.GNRSJoiningBase
import Proofs.Combinatorics.GNRSJoiningMouth
import Proofs.Combinatorics.GNRSGluingSystem

/-!
# The system on the near surface after the second compression

The cell is compressed a second time, along a strip between its two
rings. The disks of both active cuts and the strip are given to the
surface, which then has one opening. What is left of the cell are the
retained vertices of the common society off the strip, with the new rim.

A second strip only records that its retained vertices lie in the
societies of both cuts. These societies also contain vertices of other
cells. The new cell therefore uses the retained vertices in T₂ only, and
the strip has to lie in T₂.
-/

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph Disc Column Depth Depth.Surface Round Flat Steiner Bend Strip Function
open Depth.Surface.System

universe u
variable {V : Type u} [Fintype V]

namespace Paired
variable {F E₂ : SimpleGraph V} {K Z S₂ T₂ : Set V}
  {R : Set (List V)} {M₀ M₁ : List V} {n d n' d' m : ℕ} {B : Surface S₂ R m}
  {a₀ : Active E₂ T₂ Z M₀ n d} {a₁ : Active E₂ T₂ Z M₁ n' d'} {x y : V}
  (J : Paired F K B a₀ a₁) {D₀ : Column.Rotation a₀.P} {D₁ : Column.Rotation a₁.P}
  {r c q k w₀ : ℕ}
  {b : ThreeCuts (internal E₂ T₂) Z a₀.K (nodes a₀.L) D₀ a₀.U r c q}
  {b' : ThreeCuts (internal E₂ T₂) Z a₁.K (nodes a₁.L) D₁ a₁.U r c q}
  (σ : b.Second b' k w₀)

/-- The graph of the common society after the second compression. -/
abbrev rest (σ : b.Second b' k w₀) : SimpleGraph V :=
  torso (b.left b') ((b.common b' \ σ.dead) \ σ.keep)

omit J in
/-- A kept vertex of both societies in T₂ is retained by the strip. -/
theorem held_retained (hx : x ∈ held K σ) (t : x ∈ T₂) (s : x ∈ b.common b') : x ∈ σ.keep :=
  by_contra fun no => hx.2 ⟨t,s,no⟩

omit J in
theorem core_held (sub : T₂ ⊆ K) (t : x ∈ T₂) (core : x ∈ b.active.core ∪ b'.active.core) :
    x ∈ held K σ := ⟨sub t,fun m => dropped_off σ m.2.1 m.2.2 core⟩

omit J in
theorem keep_held (sub : T₂ ⊆ K) (t : x ∈ T₂) (s : x ∈ σ.keep) : x ∈ held K σ :=
  ⟨sub t,fun m => m.2.2 s⟩

include J

/-- Surface vertices of the cell are kept. -/
theorem surface_held (hx : x ∈ K) (s : x ∈ S₂) : x ∈ held K σ :=
  ⟨hx,fun m => dropped_off σ m.2.1 m.2.2 (J.bare b b' ⟨s,m.1⟩)⟩

/-- Each edge left by the second compression lies on the old surface, in
one of the two disks, or in the compressed common society. -/
theorem compressed_edge
    (e : (pressed F K (T₂ ∩ σ.dead) (held K σ)).Adj x y) :
    B.Edge x y ∨ b.active.closed.Adj x y ∨ b'.active.closed.Adj x y ∨
      (x ∈ T₂ ∩ σ.keep ∧ y ∈ T₂ ∩ σ.keep ∧ (rest σ).Adj x y) := by
  obtain ⟨⟨ne,link⟩,hx,hy⟩ := e
  rcases link with e | ⟨C,sub,body⟩
  · rcases J.edges x hx.1 y hy.1 e.1 with s | ⟨tx,ty,s⟩
    · exact .inl s
    by_cases p : b.active.closed.Adj x y
    · exact .inr (.inl p)
    by_cases p' : b'.active.closed.Adj x y
    · exact .inr (.inr (.inl p'))
    have zx := J.live e.1
    have zy := J.live e.1.symm
    have l : (b.left b').Adj x y := ⟨⟨⟨⟨s,tx,ty⟩,fun k => p k.1⟩,zx,zy⟩,
      ⟨⟨⟨s,tx,ty⟩,fun k => p' k.1⟩,zx,zy⟩⟩
    exact .inr (.inr (.inr ⟨⟨tx,held_retained σ hx tx ⟨b.active.before l.1,b'.active.before l.2⟩⟩,
      ⟨ty,held_retained σ hy ty ⟨b.active.before l.1.symm,b'.active.before l.2.symm⟩⟩,
      torso_edge _ l⟩))
  -- A dropped piece lies off both disks, so all its edges are residual.
  have mem {u} (hu : u ∈ C) : u ∈ T₂ ∩ (b.common b' \ σ.keep) :=
    by_contra fun no => (sub hu).2 ⟨(sub hu).1,no⟩
  have alive := body_live body
  have step {u v} (hu : u ∈ C) (e : (internal F (K \ (T₂ ∩ σ.dead))).Adj u v) :
      v ∈ T₂ ∧ (b.left b').Adj u v :=
    J.residual_step (mem hu).1 (dropped_off σ (mem hu).2.1 (mem hu).2.2) e.2.2.1 e.1
  have side {v} (hv : v ∈ held K σ)
      (t : ∃ u ∈ C, (internal F (K \ (T₂ ∩ σ.dead))).Adj v u) :
      v ∈ T₂ ∩ σ.keep ∧ ∃ u ∈ C, (b.left b').Adj v u := by
    obtain ⟨u,hu,e⟩ := t
    obtain ⟨tv,l⟩ := step hu e.symm
    exact ⟨⟨tv,held_retained σ hv tv ⟨b.active.before l.1.symm,b'.active.before l.2.symm⟩⟩,
      u,hu,l.symm⟩
  obtain ⟨sx,ex⟩ := side hx body.left
  obtain ⟨sy,ey⟩ := side hy body.right
  refine .inr (.inr (.inr ⟨sx,sy,ne,.inr ⟨C,?_,?_,ex,ey⟩⟩))
  · exact fun u hu => ⟨⟨(mem hu).2.1,fun w => (alive hu).2 ⟨(mem hu).1,w⟩⟩,(mem hu).2.2⟩
  exact body.conn.mono fun u v e => (step u.property e).2

/-- Conversely, the compressed common society is part of the cell. -/
theorem compressed_real (hx : x ∈ T₂ ∩ σ.keep) (hy : y ∈ T₂ ∩ σ.keep)
    (e : (rest σ).Adj x y) : (pressed F K (T₂ ∩ σ.dead) (held K σ)).Adj x y := by
  have real {u v} (l : (b.left b').Adj u v) (hu : u ∉ σ.dead) (hv : v ∉ σ.dead) :
      (internal F (K \ (T₂ ∩ σ.dead))).Adj u v := by
    have i := left_real l
    exact ⟨J.real i,⟨J.sub i.2.1,fun m => hu m.2⟩,⟨J.sub i.2.2,fun m => hv m.2⟩⟩
  have dx := (σ.sub hx.2).2
  have dy := (σ.sub hy.2).2
  refine ⟨⟨e.1,?_⟩,keep_held σ J.sub hx.1 hx.2,keep_held σ J.sub hy.1 hy.2⟩
  rcases e.2 with l | ⟨C,sub,body⟩
  · exact .inl (real l dx dy)
  have inside : C ⊆ T₂ := by
    obtain ⟨u,hu,l⟩ := body.left
    exact fun v hv => Disc.propagate (P := fun v => v ∈ T₂) body.conn hu (left_real l).2.2
      (fun _ _ _ _ e _ => (left_real e).2.2) hv
  refine .inr ⟨C,fun u hu => ⟨J.sub (inside hu),fun m => m.2 ⟨inside hu,?_⟩⟩,?_,?_,?_⟩
  · exact ⟨(sub hu).1.1,(sub hu).2⟩
  · exact body.conn.mono fun u v e => real e (sub u.property).1.2 (sub v.property).1.2
  · obtain ⟨u,hu,l⟩ := body.left
    exact ⟨u,hu,real l dx (sub hu).1.2⟩
  obtain ⟨u,hu,l⟩ := body.right
  exact ⟨u,hu,real l dy (sub hu).1.2⟩

#print axioms held_retained
#print axioms core_held
#print axioms keep_held
#print axioms surface_held
#print axioms compressed_edge
#print axioms compressed_real
end Paired

/-- The system on the surface which has absorbed both disks and the second
strip. The new cell keeps the retained vertices of T₂ off the strip. -/
theorem Twin.near_system_inner {G H : SimpleGraph V} {S Z W K : Set V} {q m t n d : ℕ}
    {i : Fin q}
    {f : Fin q → List V} {cell : Fin q → Set V} {net : Fin q → SimpleGraph V}
    {a : Active (net i) (cell i) Z (f i) n d} {A : Surface S (Set.range f) m}
    {D : Column.Rotation a.P} {c e : ℕ}
    {h : Halo (internal (net i) (cell i)) Z a.K (nodes a.L) D (a.U.wheel c).rim}
    {g : Halo (internal (net i) (cell i)) Z a.K (nodes a.L) D (a.U.wheel e).rim}
    {ℓ N M : ℕ} (tw : Twin a A h g W K ℓ N M) (base : Base t G S Z A cell net i W K H)
    (live : ∀ ⦃x y⦄, (pressed (net i) (cell i) W K).Adj x y → x ∉ Z ∪ W)
    {D₀ : Column.Rotation (tw.act 0).P} {D₁ : Column.Rotation (tw.act 1).P} {r c₁ q₁ k w₀ : ℕ}
    {b : tw.Cut 0 D₀ r c₁ q₁} {b' : tw.Cut 1 D₁ r c₁ q₁} (σ : b.Second b' k w₀)
    (inner : σ.patch ⊆ tw.T₂)
    -- the near surface, built separately
    {L : List V} {m' : ℕ}
    (B : Surface (tw.S' ∪ b.active.core ∪ b'.active.core ∪ σ.patch)
      (Set.range (revise {i} f (fun _ : Fin 1 => L))) m')
    (per : Perimeters (revise {i} f (fun _ : Fin 1 => L)))
    (edges : ∀ x y, B.Edge x y ↔
      ((tw.surf.Edge x y ∨ (b.active.sheet (tw.act 0).robust).graph.Adj x y) ∨
        (b'.active.sheet (tw.act 1).robust).graph.Adj x y) ∨
      (tile (torso (b.left b') ((b.common b' \ σ.dead) \ σ.keep)) σ.patch
        (σ.box.box σ.X σ.Y).rim).Adj x y)
    -- the new rim: the two fronts of the strip and the rest of both wheels
    (front : σ.box.fronts σ.X σ.Y ⊆ nodes L)
    (stay : ThreeCuts.rims (tw.act 0).U (tw.act 1).U (r+c₁) (r+c₁) \ σ.patch ⊆ nodes L)
    (next : nodes L ⊆ ThreeCuts.rims (tw.act 0).U (tw.act 1).U (r+c₁) (r+c₁) ∪ σ.patch) :
    let W₂ := tw.T₂ ∩ σ.dead
    let J := survivors (tw.T₂ ∩ σ.keep) σ.patch {L}
    let F := internal (torso (b.left b') ((b.common b' \ σ.dead) \ σ.keep)) J
    ∃ (H' : SimpleGraph V) (B' : Surface (tw.S' ∪ b.active.core ∪ b'.active.core ∪ σ.patch)
        (Set.range (revise {i} f (fun _ : Fin 1 => L))) m'),
      Disjoint S (Z ∪ (W ∪ W₂)) ∧
      Surface.System H' (Z ∪ (W ∪ W₂)) B' (revise {i} cell (fun _ : Fin 1 => J))
        (revise {i} net (fun _ : Fin 1 => F)) ∧
      Faithful H' (Z ∪ (W ∪ W₂)) (revise {i} cell (fun _ : Fin 1 => J))
        (revise {i} net (fun _ : Fin 1 => F)) ∧
      Supported H' (unionCells (tw.S' ∪ b.active.core ∪ b'.active.core ∪ σ.patch)
        (revise {i} cell (fun _ : Fin 1 => J)) ∪ (Z ∪ (W ∪ W₂))) ∧
      NoBiclique H' (Z ∪ (W ∪ W₂)) t ∧ Returns G S H' S (Z ∪ (W ∪ W₂)) ∧
      (∀ x y, B'.Edge x y ↔ B.Edge x y) ∧
      pressed (pressed (net i) (cell i) W K) K W₂ (Paired.held K σ) ≤ H' := by
  intro W₂ J F
  have pr := tw.joint live
  -- The two rims of the active cuts are retained and lie in T₂.
  have coreT : b.active.core ∪ b'.active.core ⊆ tw.T₂ :=
    Set.union_subset (fun _ m => (tw.act 0).sub m.1) fun _ m => (tw.act 1).sub m.1
  have rimC : ThreeCuts.rims (tw.act 0).U (tw.act 1).U (r+c₁) (r+c₁) ⊆
      b.active.core ∪ b'.active.core :=
    Set.union_subset_union (fun _ m => b.active.rim m) fun _ m => b'.active.rim m
  have LK : nodes L ⊆ tw.T₂ ∩ σ.keep := fun x m => (next m).elim
    (fun k => ⟨coreT (rimC k),σ.retain k⟩) fun k => ⟨inner k,σ.inside k⟩
  have JK : J ⊆ tw.T₂ ∩ σ.keep := by
    rintro x (m|m)
    · exact m.1
    exact LK (exposed_one.subset m)
  have LJ : nodes L ⊆ J := fun x m => .inr (exposed_one.superset m)
  have JH : J ⊆ Paired.held K σ := fun x m =>
    Paired.keep_held σ tw.step.sub (JK m).1 (JK m).2
  -- The first strip and the disks only add kept vertices.
  have oldS : S ⊆ tw.S' := tw.step.old
  have rimK : nodes (f i) ⊆ Paired.held K σ := fun x m =>
    pr.surface_held σ (base.rim m) (oldS ((base.sys.meet i).superset m).1)
  obtain ⟨H',clean,sys,faith,supp,no,back⟩ := base.again (pr.shrink σ) rimK
  have grow : tw.S' ⊆ S ∪ Paired.held K σ := fun x m =>
    (tw.step.support m).imp_right fun k => pr.surface_held σ k m
  have cover : Paired.held K σ ⊆
      (tw.S' ∪ b.active.core ∪ b'.active.core ∪ σ.patch) ∪ J := by
    intro x hx
    rcases pr.cover hx.1 with s | ht
    · exact .inl (.inl (.inl (.inl s)))
    by_cases p : x ∈ b.active.core
    · exact .inl (.inl (.inl (.inr p)))
    by_cases p' : x ∈ b'.active.core
    · exact .inl (.inl (.inr p'))
    by_cases s : x ∈ σ.patch
    · exact .inl (.inr s)
    exact .inr (.inl ⟨⟨ht,Paired.held_retained σ hx ht ⟨b.active.society_iff.mpr (.inl p),
      b'.active.society_iff.mpr (.inl p')⟩⟩,s⟩)
  have one : Set.range (fun _ : Fin 1 => L) = {L} := Assignment.range_one L
  have same : Set.range (revise {i} f (fun _ : Fin 1 => L)) =
      {L} ∪ others f i := by rw [range_eq,one]; rfl
  let B₀ := B.reindex same
  have win : Window (tw.S' ∪ b.active.core ∪ b'.active.core ∪ σ.patch) J {L} (others f i) := by
    refine ⟨Set.Subset.antisymm ?_ ?_,fun x y e m => tw.window.off x y e (JK m).1⟩
    · rintro x ⟨s,m|m⟩
      · rw [exposed_one]
        have core : x ∈ b.active.core ∪ b'.active.core := by
          rcases s with ((s|s)|s)|s
          · exact pr.bare b b' ⟨s,m.1.1⟩
          · exact .inl s
          · exact .inr s
          exact (m.2 s).elim
        exact stay ⟨Paired.common_off (σ.sub m.1.2).1 core,m.2⟩
      exact m
    intro x m
    have m := exposed_one.subset m
    refine ⟨?_,LJ m⟩
    rcases next m with k|k
    · rcases rimC k with k|k
      · exact .inl (.inl (.inr k))
      exact .inl (.inr k)
    exact .inr k
  have nd : L.Nodup := by simpa [System.add] using per.nd (index {i} 1 (.inr 0))
  have long : 3 ≤ L.length := by simpa [System.add] using per.long (index {i} 1 (.inr 0))
  have part := Assignment.single (Paired.rest σ) win nd long
  have adv : Advance A (update cell i (Paired.held K σ) i)
      (update net i (pressed (pressed (net i) (cell i) W K) K W₂ (Paired.held K σ)) i)
      B₀ J ∅ (Paired.rest σ) := by
    rw [update_self,update_self]
    refine ⟨?_,?_,JH,Set.empty_subset _,fun x hx => .inl (cover hx),?_,?_⟩
    · exact fun x m => .inl (.inl (.inl (oldS m)))
    · rintro x (((m|m)|m)|m)
      · exact grow m
      · exact .inr (Paired.core_held σ tw.step.sub (coreT (.inl m)) (.inl m))
      · exact .inr (Paired.core_held σ tw.step.sub (coreT (.inr m)) (.inr m))
      exact .inr (Paired.keep_held σ tw.step.sub (inner m) (σ.inside m))
    · exact fun x y e => (edges x y).mpr (.inl (.inl (.inl (tw.step.kept x y e))))
    intro x _ y _ e
    rcases pr.compressed_edge σ e with s|s|s|⟨hx,hy,s⟩
    · exact .inl ((edges x y).mpr (.inl (.inl (.inl s))))
    · exact .inl ((edges x y).mpr (.inl (.inl (.inr
        ((b.active.sheet_adj (tw.act 0).robust).mpr (.inl s))))))
    · exact .inl ((edges x y).mpr (.inl (.inr
        ((b'.active.sheet_adj (tw.act 1).robust).mpr (.inl s)))))
    -- An edge of the common society leaves the strip only at its fronts.
    have leave {x y} (hx : x ∈ σ.patch) (hy : y ∈ tw.T₂ ∩ σ.keep) (off : y ∉ σ.patch)
        (e : (Paired.rest σ).Adj x y) : x ∈ J ∧ y ∈ J :=
      ⟨LJ (front (σ.exit x hx y ⟨hy.2,off⟩ e)),.inl ⟨hy,off⟩⟩
    by_cases px : x ∈ σ.patch
    · by_cases py : y ∈ σ.patch
      · exact .inl ((edges x y).mpr (.inr (.inl ⟨s,px,py⟩)))
      obtain ⟨u,v⟩ := leave px hy py s
      exact .inr ⟨u,v,s⟩
    by_cases py : y ∈ σ.patch
    · obtain ⟨u,v⟩ := leave py hx px s.symm
      exact .inr ⟨v,u,s⟩
    exact .inr ⟨.inl ⟨hx,px⟩,.inl ⟨hy,py⟩,s⟩
  have real : Narrow
      (update net i (pressed (pressed (net i) (cell i) W K) K W₂ (Paired.held K σ)) i)
      (Paired.rest σ) J ∅ := by
    rw [update_self]
    exact fun x hx y hy e => ⟨pr.compressed_real σ (JK hx) (JK hy) e,id,id⟩
  obtain ⟨B',s,o,-,ed⟩ := sys.rejoin faith adv real part one.symm no
  have gr : Assignment.graph (Paired.rest σ) ∅ (fun _ : Fin 1 => J) = fun _ : Fin 1 => F := by
    funext j
    ext x y
    exact ⟨fun k => ⟨k.1,k.2.1.1,k.2.2.1⟩,fun k => ⟨k.1,⟨k.2.1,id⟩,⟨k.2.2,id⟩⟩⟩
  simp only [Set.union_empty] at s o
  rw [gr,revise_update,revise_update] at s o
  refine ⟨H',B',clean,s,o,?_,no,back,ed,?_⟩
  · intro x y k
    rcases supp k with (v | ⟨j,v⟩) | v
    · exact .inl (.inl (.inl (.inl (.inl (oldS v)))))
    · by_cases eq : j = i
      · subst eq
        rw [update_self] at v
        rcases cover v with w|w
        · exact .inl (.inl w)
        refine .inl (.inr ⟨index {j} 1 (.inr 0),?_⟩)
        rw [System.add]
        exact w
      refine .inl (.inr ⟨index {i} 1 (.inl ⟨j,eq⟩),?_⟩)
      rw [System.old]
      rwa [update_of_ne eq] at v
    exact .inr v
  intro x y k
  have w := faith i
  rw [update_self,update_self] at w
  exact (w x k.2.1 y k.2.2 k).1

#print axioms Twin.near_system_inner
end GNRS.Tiles
