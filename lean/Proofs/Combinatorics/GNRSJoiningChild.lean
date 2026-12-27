import Proofs.Combinatorics.GNRSJoiningState
import Proofs.Combinatorics.GNRSJoiningNear
import Proofs.Combinatorics.GNRSJoiningInside
import Proofs.Combinatorics.GNRSJoiningRecord

/-!
# The ring around the second strip is a child of the parent

The rows of the new ring are rows r+c₁ to r+c₁+δ of the first ring, on
some of its columns. The one delicate point is what a parent's column
does after the last common row. If it is still on that row, the column of
the first ring leads on to the inner rim of the new ring and avoids all
earlier rows. From the next row on, the column lies behind the inner cut
of the first ring, where the new cell has only its inner rim.
-/

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph Disc List Column Depth Depth.Surface Round Flat Steiner Bend Strip Function
  Flat.ThreeCuts.Second Flat.Channel.Fan

universe u
variable {V : Type u}

/-- Connected sets which all meet one connected set have a connected
union with it. -/
theorem hub_connected {P : SimpleGraph V} {A : Set V} {F : Set (Set V)}
    (base : (P.induce A).Connected)
    (all : ∀ B ∈ F, (P.induce B).Connected ∧ (B ∩ A).Nonempty) :
    (P.induce (A ∪ ⋃₀ F)).Connected := by
  obtain ⟨⟨o,ho⟩⟩ := base.nonempty
  have reach (x) (hx : x ∈ A ∪ ⋃₀ F) :
      (P.induce (A ∪ ⋃₀ F)).Reachable ⟨x,hx⟩ ⟨o,.inl ho⟩ := by
    -- Each piece together with A is connected and lies in the union.
    have lift {B : Set V} (sub : B ⊆ A ∪ ⋃₀ F) (c : (P.induce B).Connected) (m : x ∈ B)
        (k : o ∈ B) : (P.induce (A ∪ ⋃₀ F)).Reachable ⟨x,hx⟩ ⟨o,.inl ho⟩ :=
      (c.preconnected ⟨x,m⟩ ⟨o,k⟩).map (SimpleGraph.induceHomOfLE P sub).toHom
    rcases hx with m|⟨B,hB,m⟩
    · exact lift Set.subset_union_left base m ho
    obtain ⟨c,y,hy,k⟩ := all B hB
    exact lift (Set.union_subset (fun _ t => .inr ⟨B,hB,t⟩) Set.subset_union_left)
      (induce_union_connected c.preconnected base.preconnected ⟨y,hy,k⟩) (.inl m) (.inr ho)
  have : Nonempty ↥(A ∪ ⋃₀ F) := ⟨⟨o,.inl ho⟩⟩
  exact ⟨fun x y => (reach x x.2).trans (reach y y.2).symm⟩

variable [Fintype V] {E : SimpleGraph V} {T Z S : Set V} {q m n d : ℕ}
  {f : Fin q → List V} {i : Fin q} {a : Active E T Z (f i) n d} {A : Surface S (Set.range f) m}
  {D : Column.Rotation a.P} {c e : ℕ}
  {h : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel c).rim}
  {g : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel e).rim}
  {W K : Set V} {ℓ N M : ℕ}

namespace Tie
variable {tw : Twin a A h g W K ℓ N M} {D₀ : Column.Rotation (tw.act 0).P}
  {D₁ : Column.Rotation (tw.act 1).P} {r c₁ q₁ k w₀ : ℕ} {b : tw.Cut 0 D₀ r c₁ q₁}
  {b' : tw.Cut 1 D₁ r c₁ q₁} {σ : b.Second b' k w₀} {w δ : ℕ} (o : Tie tw σ w δ) {x y : V}
include o

theorem core_active : o.h₀.core ⊆ b.active.core :=
  core_sub b o.o₀ (by omega) (by have := o.room₀; omega)

/-- The strip lies in the common society and is retained. -/
theorem patch_keep : σ.patch ⊆ tw.T₂ ∩ σ.keep := fun _ m => ⟨patch_sub o.framed m,σ.inside m⟩

omit o in
/-- The boundary of the strip lies in the strip. -/
theorem box_patch : nodes (σ.box.box σ.X σ.Y).rim ⊆ σ.patch := σ.ladder.frame.inside

theorem outer_keep : nodes o.outer ⊆ tw.T₂ ∩ σ.keep := by
  have rim₀ : nodes ((tw.act 0).U.wheel (r+c₁)).rim ⊆ tw.T₂ ∩ σ.keep := fun x m =>
    ⟨(tw.act 0).sub (b.active.rim m).1,σ.retain (.inl m)⟩
  have rim₁ : nodes ((tw.act 1).U.wheel (r+c₁)).rim ⊆ tw.T₂ ∩ σ.keep := fun x m =>
    ⟨(tw.act 1).sub (b'.active.rim m).1,σ.retain (.inr m)⟩
  have box := (box_patch (σ := σ)).trans o.patch_keep
  rw [o.same₀.vertices] at rim₀
  rw [o.same₁.vertices] at rim₁
  intro x m
  have cases : x ∈ nodes (Depth.Strip.two σ.box.a σ.box.U σ.box.b o.M₀) ∨
      x ∈ nodes (Depth.Strip.two σ.box.c σ.box.O σ.box.r o.M₁) ∨
      x ∈ nodes (σ.box.box σ.X σ.Y).rim := by
    simp only [outer,outerRim,Corners.box,Corners.rim,Depth.Strip.two,Depth.Strip.four,
      mem_nodes,List.mem_cons,List.mem_append,List.mem_reverse] at m ⊢
    tauto
  rcases cases with t|t|t
  · exact rim₀ t
  · exact rim₁ t
  exact box t

/-- A rim vertex of an active cut is on the strip or on the new ring. -/
theorem rims_outer (m : x ∈ ThreeCuts.rims (tw.act 0).U (tw.act 1).U (r+c₁) (r+c₁))
    (off : x ∉ σ.patch) : x ∈ nodes o.outer := by
  have box := fun t => off (box_patch t)
  rcases m with m|m
  · have m := o.same₀.vertices.subset m
    simp only [outer,outerRim,Corners.box,Corners.rim,Depth.Strip.two,Depth.Strip.four,
      mem_nodes,List.mem_cons,List.mem_append,List.mem_reverse] at m box ⊢
    tauto
  have m := o.same₁.vertices.subset m
  simp only [outer,outerRim,Corners.box,Corners.rim,Depth.Strip.two,Depth.Strip.four,
    mem_nodes,List.mem_cons,List.mem_append,List.mem_reverse] at m box ⊢
  tauto

theorem core_keep : o.core ⊆ tw.T₂ ∩ σ.keep := by
  rintro x (m|m)
  · exact m.1
  exact o.outer_keep (exposed_one.subset m)

theorem outer_loop : nodes o.outer ⊆ o.loop := o.ring.inside

/-- In the disks of the two cuts the new cell has only its ring. -/
theorem cell_loop (hx : x ∈ o.cell) (core : x ∈ b.active.core ∪ b'.active.core) :
    x ∈ o.loop := by
  rcases hx with (m|m)|m
  · exact o.outer_loop (o.rims_outer (Paired.common_off (σ.sub m.1.2).1 core) m.2)
  · exact o.outer_loop (exposed_one.subset m)
  exact m

/-- Each vertex of the ring lies on the strip or in one of the disks. -/
theorem loop_parts (hx : x ∈ o.loop) :
    x ∈ σ.patch ∨ x ∈ b.active.core ∪ b'.active.core := by
  rcases hx with ((m|m)|m)|m
  · exact .inr (.inl (rest_core o.f₀ m))
  · exact .inl (o.cut.left_sub m)
  · exact .inr (.inr (rest_core' o.f₁ m))
  exact .inl (o.cut.right_sub m)

omit o in
theorem cores_society : b.active.core ∪ b'.active.core ⊆ tw.T₂ :=
  Set.union_subset (fun _ m => (tw.act 0).sub m.1) fun _ m => (tw.act 1).sub m.1

theorem cell_held (sub : tw.T₂ ⊆ K) : o.cell ⊆ tw.T₂ ∩ Paired.held K σ := by
  rintro x (m|m)
  · have m := o.core_keep m
    exact ⟨m.1,Paired.keep_held σ sub m.1 m.2⟩
  rcases o.loop_parts m with t|t
  · have t := o.patch_keep t
    exact ⟨t.1,Paired.keep_held σ sub t.1 t.2⟩
  exact ⟨cores_society t,Paired.core_held σ sub (cores_society t) t⟩

/-- Behind the inner cut of the first ring the new cell has only the
inner rim of the new ring. -/
theorem deep_bare (hx : x ∈ o.cell) (deep : x ∈ o.h₀.core) : x ∈ nodes o.bare := by
  have up := o.core_active deep
  have off := Set.disjoint_left.mp
    (σ.deep_off o.o₀ (by have := o.some; omega) (by have := o.room₀; omega)) deep
  rcases o.cell_loop hx (.inl up) with ((m|m)|m)|m
  · exact (loop_rim_parts o.f₀.far o.f₁.far o.cut.P o.cut.Q _ _ _ _).1
      (o.f₀.far_long (o.f₀.rest_low.subset ⟨m,deep⟩))
  · exact (off (o.cut.left_sub m)).elim
  · exact (Set.disjoint_left.mp (cores_apart tw.dis b b') up (rest_core' o.f₁ m)).elim
  exact (off (o.cut.right_sub m)).elim

/-- All edges of the new cell are edges of the compressed graph. -/
theorem net_real (live : ∀ ⦃x y⦄, (pressed E T W K).Adj x y → x ∉ Z ∪ W)
    (e : o.net.Adj x y) :
    (pressed (pressed E T W K) K o.paid (Paired.held K σ)).Adj x y := by
  have pr := tw.joint live
  have sub := tw.step.sub
  rcases e with e|e
  · exact pr.compressed_real σ (o.core_keep e.2.1) (o.core_keep e.2.2) e.1.1
  -- An edge of a ring between two vertices of the disks is an old edge.
  have old (s : (internal tw.E₂ tw.T₂).Adj x y)
      (hx : x ∈ b.active.core ∪ b'.active.core) (hy : y ∈ b.active.core ∪ b'.active.core) :
      (pressed (pressed E T W K) K o.paid (Paired.held K σ)).Adj x y := by
    have away {z} (m : z ∈ b.active.core ∪ b'.active.core) : z ∉ o.paid := fun t =>
      Set.disjoint_left.mp σ.clean t.2 m
    exact ⟨⟨s.1.ne,.inl ⟨pr.real s,⟨sub s.2.1,away hx⟩,⟨sub s.2.2,away hy⟩⟩⟩,
      Paired.core_held σ sub s.2.1 hx,Paired.core_held σ sub s.2.2 hy⟩
  rcases loop_edge o.framed o.cut o.f₀ o.f₁ e with (e|e)|⟨hx,hy,e⟩
  · have t := e
    rw [← b.active.supported] at t
    have ends := t.elim And.right fun s =>
      ⟨b.active.rim s.2.left,b.active.rim s.2.right⟩
    exact old (b.active.sheet_edge _ e) (.inl ends.1) (.inl ends.2)
  · have t := e
    rw [← b'.active.supported] at t
    have ends := t.elim And.right fun s =>
      ⟨b'.active.rim s.2.left,b'.active.rim s.2.right⟩
    exact old (b'.active.sheet_edge _ e) (.inr ends.1) (.inr ends.2)
  exact pr.compressed_real σ (o.patch_keep hx) (o.patch_keep hy) e

/-- From a vertex of the ring on row r+c₁+δ of the first ring, its column
leads to the inner rim of the new ring off the earlier rows. -/
theorem lead_out (j : Fin w) (hx : x ∈ o.cell)
    (m : x ∈ (tw.act 0).U.sectionAt (r+c₁+δ) (o.col j)) :
    ∃ B : Set V, (o.graph.induce B).Connected ∧ x ∈ B ∧ (B ∩ nodes o.bare).Nonempty ∧
      ∀ i < δ, Disjoint (B \ nodes o.bare) (nodes (o.U.wheel i).rim) := by
  have pos := o.some
  have room := o.room₀
  have start := b.pos
  let Q := (tw.act 0).U.fullColumn (r+c₁+δ) (r+c₁+δ+1) (o.col j)
  have fit := o.o₀.band_zone b.nest b.mid (tw.act 0).robust (by omega) (by omega) (by omega)
  have conn := column_strip (tw.act 0).robust fit (r := r+c₁+δ) (by omega) (by omega)
    (by omega) (by omega) (o.col j)
  have hQ : x ∈ Q := .inl ⟨_,le_rfl,by omega,m⟩
  have core : x ∈ b.active.core := (fit (Flat.Channel.full_band (by omega)
    (Flat.Channel.full_mono (by omega) hQ))).1
  -- The row is beyond the wheel of the strip, so x is not on the strip.
  have off : x ∉ σ.patch := by
    intro t
    have s := σ.on_upper t core
    rcases m with m|m
    · exact Set.disjoint_left.mp ((tw.act 0).U.apart (r+c₁) (by omega) (r+c₁+δ) (by omega)
        (by omega)) s (((tw.act 0).U.wheel _).sub _ m)
    exact Set.disjoint_left.mp ((tw.act 0).U.clear _ (by omega) _ (r+c₁) (by omega)) m s
  have rest : x ∈ o.f₀.rest := by
    rcases o.cell_loop hx (.inl core) with ((t|t)|t)|t
    · exact t
    · exact (off (o.cut.left_sub t)).elim
    · exact (Set.disjoint_left.mp (cores_apart tw.dis b b') core (rest_core' o.f₁ t)).elim
    exact (off (o.cut.right_sub t)).elim
  have last : (tw.act 0).U.stop (r+c₁+δ) (o.col j) ∈
      ((tw.act 0).U.wheel (r+c₁+δ+1)).block (o.col j) := (tw.act 0).U.last _ (by omega) _
  obtain ⟨B,sub,bc,hB,y,yB,yf⟩ := o.f₀.reach_far conn (z := (tw.act 0).U.stop (r+c₁+δ) (o.col j))
    (.inr last) (o.h₀.rim (((tw.act 0).U.wheel _).sub _ last)) hQ rest
  have far := (loop_rim_parts o.f₀.far o.f₁.far o.cut.P o.cut.Q (σ.pin true o.x)
    (σ.pin true o.y) (σ.pin false o.y) (σ.pin false o.x)).1
  have up : o.f₀.restG ≤ o.graph := fun _ _ e => .inl (.inl (.inl e))
  refine ⟨B,bc.mono fun _ _ e => up e,hB,⟨y,yB,far yf⟩,fun i hi => ?_⟩
  refine Set.disjoint_left.mpr fun z ⟨hz,no⟩ t => ?_
  rcases sub hz with s|s
  · exact Set.disjoint_left.mp (o.later i hi.le δ hi (by omega) (o.col j)) (.inr s) t
  -- The block on the next row is behind the inner cut.
  have ring : z ∈ o.loop := o.crossing.sub (.inl ⟨i,Nat.zero_le _,by omega,t⟩)
  exact no (o.deep_bare (.inr ring) (o.h₀.rim (((tw.act 0).U.wheel _).sub _ s)))

/-- (P4) The new ring is a child of the parent. The orientation of the
cut at row e is not needed, since the gates and `under` of the first ring
already keep the common society inside that row. -/
theorem inside (_og : Oriented a.U e g) (ed : e ≤ d)
    (live : ∀ ⦃x y⦄, (pressed E T W K).Adj x y → x ∉ Z ∪ W) {Z' : Set V}
    (meet : o.core ∩ o.loop = nodes o.outer) (clean : Disjoint o.loop Z') :
    Inside a (o.active meet clean) (tw.col 0 ∘ o.col) (tw.base 0+(r+c₁)) e
      (pressed (pressed E T W K) K o.paid (Paired.held K σ)) (Paired.held K σ) g := by
  have pos := o.some
  have room := o.room₀
  have r₁ := b.pos
  have w₁ := tw.place 0
  have wide := w₁.room
  have sub := tw.step.sub
  have he : 1 ≤ e := by omega
  have cell := o.cell_held sub
  -- The gates at row e are behind the common society.
  have gate (j) : a.U.stop (e-1) j ∉ tw.T₂ := fun t =>
    w₁.under (.inl t) (g.rim (a.U.stop_rim he ed j))
  refine w₁.wrap_of_outer (r := r+c₁) (q := δ) (by omega) ?_ ⟨tw.v,?_⟩ ?_ ?_ ?_ cell ?_ ?_ ?_ ?_ ?_
  · rintro x ⟨hx,no⟩
    by_contra t
    exact no ⟨hx,fun s => t s.1⟩
  · exact fun i j ij => tw.mono 0 (o.inc ij)
  · intro i _ j
    exact congrFun (congrFun o.start i) j
  · intro i _ j
    exact congrFun (congrFun o.stop i) j
  · intro i _ j
    exact congrFun (congrFun o.mid i) j
  · exact fun x y e => o.net_real live e.1
  · rintro _ ⟨j,rfl⟩
    exact ⟨w₁.gates ⟨j,rfl⟩,fun t => gate j t.1⟩
  · intro j
    obtain ⟨s,t⟩ := w₁.column (by omega) (by omega) b.mid (o.col j)
    exact (private_mono a.U (by omega) _).trans
      (Paired.held_core σ s (t.trans Set.subset_union_left))
  · intro i hi j x m
    rw [Nat.add_assoc] at m
    exact (o.U.wheel i).sub _ ((o.block i hi.le j).subset (tw.blocks 0 _ (by omega) _ m))
  intro j
  obtain ⟨A₀,-,conn,row,bare,off⟩ := (o.active meet clean).outer_part
  let F : Set (Set V) := {B | (o.graph.induce B).Connected ∧ (B ∩ nodes o.bare).Nonempty ∧
    ∀ i < δ, Disjoint (B \ nodes o.bare) (nodes (o.U.wheel i).rim)}
  refine ⟨A₀ ∪ ⋃₀ F,hub_connected conn fun B m =>
    ⟨m.1,m.2.1.mono (Set.inter_subset_inter_right _ bare)⟩,
    ?_,.inl (row (o.U.stop_rim pos le_rfl j)),?_⟩
  · rintro x ⟨hx,m⟩
    rcases m with rfl|⟨t,lo,up,m⟩
    · exact (gate _ (cell hx).1).elim
    by_cases eq : t = tw.base 0+(r+c₁+δ)
    · subst eq
      have s : x ∈ (tw.act 0).U.sectionAt (r+c₁+δ) (o.col j) := by
        rcases m with m|m
        · exact .inl (tw.blocks 0 _ (by omega) _ m)
        refine .inr ?_
        rw [w₁.mid _ (by omega)]
        exact m
      obtain ⟨B,bc,hB,ne,out⟩ := o.lead_out j hx s
      exact .inr ⟨B,⟨bc,ne,out⟩,hB⟩
    -- From the next row on the column is behind the inner cut.
    refine .inl (bare (o.deep_bare hx ?_))
    exact (w₁.column (ρ := r+c₁+δ+1) (by omega) (by omega) o.o₀ (o.col j)).2
      ⟨.inr ⟨t,by omega,up,m⟩,(cell hx).1⟩
  intro i hi iq
  refine Set.disjoint_union_left.mpr ⟨off i hi iq,Set.disjoint_left.mpr ?_⟩
  rintro x ⟨B,m,hB⟩ t
  by_cases k : x ∈ nodes o.bare
  · exact Set.disjoint_left.mp (off i hi iq) (bare k) t
  exact Set.disjoint_left.mp (m.2.2 i iq) ⟨hB,k⟩ t

#print axioms hub_connected
#print axioms core_active
#print axioms patch_keep
#print axioms box_patch
#print axioms outer_keep
#print axioms rims_outer
#print axioms core_keep
#print axioms outer_loop
#print axioms cell_loop
#print axioms loop_parts
#print axioms cores_society
#print axioms cell_held
#print axioms deep_bare
#print axioms net_real
#print axioms lead_out
#print axioms inside
end Tie
end GNRS.Tiles
