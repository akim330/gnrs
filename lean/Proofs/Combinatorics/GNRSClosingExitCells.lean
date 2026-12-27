import Proofs.Combinatorics.GNRSClosingExitRooms
import Proofs.Combinatorics.GNRSExtractingApex
import Proofs.Combinatorics.GNRSSurgeryShapeStages

/-!
# The new system with two cells

From the separated state `Rooms` we obtain both parts of the second
outcome of the surgery step that do not depend on the patterns.

* `Rooms.next` is the new system with the two cells.
* `Rooms.parted` places both cells in the parent, separated by the
  parallel chords of the strip.

No piece is dropped here. The surrounding graph is the graph H of the
first compression, and only the separator X is moved to the exceptional
set. Therefore the lift of `Rooms.next` is the lift of that compression.
-/

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph Disc Column Depth Depth.Surface Round Flat Steiner Bend Strip Function
open Depth.Surface.System

universe u

/-- Delete X and change nothing else. -/
def Press.only {V : Type*} (F : SimpleGraph V) {K X : Set V} (paid : X ⊆ K) :
    Press F F K (K \ X) X where
  lift B := B
  sub := Set.sdiff_subset
  paid := paid
  off := Set.disjoint_sdiff_left
  keep _ _ := Set.Subset.rfl
  extra _ _ := Set.subset_union_left
  mono _ _ h _ := h
  conn _ _ c := c
  apart _ _ _ _ dis := dis

/-- Replacing the entry at i has no effect on a list from which that
entry is removed. -/
theorem revise_updated {α : Type*} {q b : ℕ} (i : Fin q) (g : Fin q → α) (y : α)
    (r : Fin b → α) : revise {i} (update g i y) r = revise {i} g r := by
  funext t
  obtain ⟨j | j,rfl⟩ := (index {i} b).surjective t
  · rw [Depth.Surface.System.old,Depth.Surface.System.old,
      update_of_ne (show (j : Fin q) ≠ i from j.property)]
  rw [Depth.Surface.System.add,Depth.Surface.System.add]

variable {V : Type u}

/-- The same ring for an equal description of the exceptional set. -/
def Active.regard {E : SimpleGraph V} {T Z Z' : Set V} {M : List V} {n d : ℕ}
    (a : Active E T Z M n d) (eq : Z = Z') : Active E T Z' M n d where
  P := a.P
  K := a.K
  L := a.L
  U := a.U
  ring := a.ring
  robust := a.robust
  crossing := a.crossing
  sub := a.sub
  real := a.real
  casing := eq ▸ a.casing

variable [Fintype V]

theorem Inside.regard {E E' F : SimpleGraph V} {T T' Z Z₁ Z₂ K : Set V} {M M' : List V}
    {n d n' d' s e : ℕ} {a : Active E T Z M n d} {a' : Active E' T' Z₁ M' n' d'}
    {f : Fin n' → Fin n} {D : Column.Rotation a.P}
    {l : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel e).rim}
    (w : Inside a a' f s e F K l) (eq : Z₁ = Z₂) : Inside a (a'.regard eq) f s e F K l := by
  subst eq
  exact w

variable {t : ℕ} {G H : SimpleGraph V} {S Z : Set V} {q m : ℕ} {f : Fin q → List V}
  {cell : Fin q → Set V} {net : Fin q → SimpleGraph V} {i : Fin q} {n d : ℕ}
  {a : Active (net i) (cell i) Z (f i) n d} {A : Surface S (Set.range f) m}
  {D : Column.Rotation a.P} {c e : ℕ}
  {h : Halo (internal (net i) (cell i)) Z a.K (nodes a.L) D (a.U.wheel c).rim}
  {g : Halo (internal (net i) (cell i)) Z a.K (nodes a.L) D (a.U.wheel e).rim}
  {W K : Set V} {ℓ n₁ d₁ : ℕ}

namespace Rooms
variable {tw : Twin a A h g W K ℓ n₁ d₁} {X : Set V} {n₂ d₂ : ℕ} (v : Rooms tw X n₂ d₂)

/-- The vertices of the common society outside both cells. -/
def waste : Set V := tw.T₂ \ (v.C 0 ∪ v.C 1)

theorem waste_all : (Z ∪ W) ∪ (∅ ∪ v.waste) = Z ∪ (W ∪ X) := by
  rw [Set.empty_union,← Set.union_assoc]
  apply Set.Subset.antisymm
  · rintro x (m | ⟨t,no⟩)
    · exact .inl m
    exact (v.cover t).resolve_left no
  rintro x (m | m)
  · exact .inl m
  refine .inr ⟨v.paid m,?_⟩
  rintro (b | b)
  · exact (v.sub 0 b).2 m
  exact (v.sub 1 b).2 m

/-- The two cells as a partition of the common society. -/
theorem assign : Assignment tw.S' tw.T₂ tw.E₂ tw.r v.waste v.C := by
  have pick {x : V} (hx : x ∈ tw.T₂ \ v.waste) : ∃ j, x ∈ v.C j := by
    by_contra no
    exact hx.2 ⟨hx.1,fun b => no (b.elim (fun m => ⟨0,m⟩) fun m => ⟨1,m⟩)⟩
  refine ⟨Set.sdiff_subset,fun j => (v.sub j).trans Set.sdiff_subset,fun x hx => pick hx,
    fun j k ne => v.rooms_apart ne,v.meet,⟨?_,?_,?_⟩,?_⟩
  · exact Fin.forall_fin_two.mpr ⟨tw.sep.first,tw.sep.second⟩
  · exact Fin.forall_fin_two.mpr ⟨tw.sep.long,tw.sep.tall⟩
  · intro j k x hj hk
    by_contra ne
    exact Set.disjoint_left.mp (tw.rings ne) ((tw.act j).bare hj) ((tw.act k).bare hk)
  intro x hx y hy ad
  obtain ⟨j,hj⟩ := pick hx
  obtain ⟨k,hk⟩ := pick hy
  by_cases eq : j = k
  · exact ⟨j,hj,eq ▸ hk⟩
  exact (v.no_edge eq hj hk ad).elim

include v in
/-- No deleted vertex lies on the new surface. -/
theorem clean : Disjoint tw.S' (Z ∪ (W ∪ X)) := by
  rw [← Set.union_assoc]
  refine Set.disjoint_union_right.mpr ⟨tw.clean,?_⟩
  apply Set.disjoint_left.mpr
  intro x s m
  obtain ⟨j,r⟩ := tw.surface s (v.paid m)
  exact Set.disjoint_left.mp (v.off j) m r

/-- The system with both cells. The graph of each is that of the common
society. -/
theorem install (b : Base t G S Z A cell net i W K H) :
    ∃ B : Surface tw.S' (Set.range (revise {i} f tw.r)) (m+1),
      Surface.System H (Z ∪ (W ∪ X)) B (revise {i} cell v.C) (revise {i} net fun _ => tw.E₂) := by
  have step : Advance A (update cell i K i) (update net i (pressed (net i) (cell i) W K) i)
      tw.surf tw.T₂ ∅ tw.E₂ := by
    rw [update_self,update_self]
    exact tw.step.reindex (others_eq f i).symm rfl
  obtain ⟨B,sys,_⟩ := b.sys.install step v.assign rfl
  rw [v.waste_all,revise_updated,revise_updated] at sys
  refine ⟨B,sys.agree fun j x _ y _ ad => ?_⟩
  obtain ⟨k | k,rfl⟩ := (index {i} 2).surjective j
  · rw [Depth.Surface.System.old] at ad ⊢
    exact ad
  rw [Depth.Surface.System.add] at ad ⊢
  exact ad.1

theorem genuine (b : Base t G S Z A cell net i W K H) :
    Faithful H (Z ∪ (W ∪ X)) (revise {i} cell v.C) (revise {i} net fun _ => tw.E₂) := by
  intro j x hx y hy ad
  obtain ⟨k | k,rfl⟩ := (index {i} 2).surjective j
  · rw [Depth.Surface.System.old] at hx hy ad
    have ne : (k : Fin q) ≠ i := k.property
    have old := b.faith k x (by rwa [update_of_ne ne]) y (by rwa [update_of_ne ne])
      (by rwa [update_of_ne ne])
    -- The separator lies in another cell.
    have far {z : V} (m : z ∈ cell k) : z ∉ X := fun hz => by
      have dis := b.sys.apart k i ne
      rw [update_of_ne ne,update_self] at dis
      exact Set.disjoint_left.mp dis m (tw.society_kept (v.paid hz))
    rw [← Set.union_assoc]
    exact ⟨old.1,not_or.mpr ⟨old.2.1,far hx⟩,not_or.mpr ⟨old.2.2,far hy⟩⟩
  rw [Depth.Surface.System.add] at hx hy ad
  have kept {z : V} (m : z ∈ v.C k) : z ∈ K := tw.society_kept (v.sub k m).1
  have old := b.faith i x (by rw [update_self]; exact kept hx) y
    (by rw [update_self]; exact kept hy)
    (by rw [update_self]; exact (v.place k).edges ⟨ad,hx,hy⟩)
  rw [← Set.union_assoc]
  exact ⟨old.1,not_or.mpr ⟨old.2.1,(v.sub k hx).2⟩,not_or.mpr ⟨old.2.2,(v.sub k hy).2⟩⟩

/-- Every vertex kept by the first compression is still present. -/
theorem carried (b : Base t G S Z A cell net i W K H) :
    Supported H (unionCells tw.S' (revise {i} cell v.C) ∪ (Z ∪ (W ∪ X))) := by
  intro x y ad
  rcases b.supp ad with (s | ⟨j,m⟩) | w
  · exact .inl (.inl (tw.step.old s))
  · by_cases ne : j = i
    · subst ne
      rw [update_self] at m
      rcases tw.step.cover m with (s | u) | no
      · exact .inl (.inl s)
      · by_cases live : x ∈ Z ∪ W ∪ X
        · exact .inr (by rwa [← Set.union_assoc])
        obtain ⟨k,hk⟩ := v.home u live
        exact .inl (.inr ⟨index {j} 2 (.inr k),by rwa [Depth.Surface.System.add]⟩)
      exact no.elim
    rw [update_of_ne ne] at m
    exact .inl (.inr ⟨index {i} 2 (.inl ⟨j,ne⟩),by rwa [Depth.Surface.System.old]⟩)
  exact .inr (w.imp id Or.inl)

/-- The new system. All its data except the surface are explicit. -/
def next (b : Base t G S Z A cell net i W K H) {w n' d' : ℕ} (small : (W ∪ X).ncard ≤ w)
    (wide : n' ≤ n₂) (long : d' ≤ d₂) :
    Successor t G S Z f cell net i 2 (m+1) w n' d' where
  H := H
  S' := tw.S'
  W := W ∪ X
  K := K \ X
  F := pressed (net i) (cell i) W K
  press := tw.trim.press.trans (Press.only _ (v.paid.trans tw.society_kept))
  r := tw.r
  block := v.C
  fresh _ := tw.E₂
  surf := (v.install b).choose
  cols := v.cols
  deep := v.deep
  act j := (v.act j).regard (Set.union_assoc Z W X)
  old := tw.step.old
  small := small
  wide j := wide.trans (v.many j)
  depth j := long.trans (v.depth j)
  clean := v.clean
  sys := (v.install b).choose_spec
  faith := v.genuine b
  supp := v.carried b
  no := b.no.enlarge (Set.union_subset_union_right _ Set.subset_union_left)
  back := b.back.trans (Returns.refl H tw.step.old)
    (Set.union_subset_union_right _ Set.subset_union_left)

/-- The lift is that of the first compression. -/
theorem next_lift (b : Base t G S Z A cell net i W K H) {w n' d' : ℕ}
    (small : (W ∪ X).ncard ≤ w) (wide : n' ≤ n₂) (long : d' ≤ d₂) (B : Set V) :
    (v.next b small wide long).press.lift B = tw.trim.press.lift B := rfl

/-- The position of one cell also holds for the smaller kept set. -/
theorem placed_in (he : 1 ≤ e) (ed : e ≤ d) (j : Fin 2) :
    Inside a ((v.act j).regard (Set.union_assoc Z W X)) (tw.col j ∘ v.pick j) (v.base j) e
      (pressed (net i) (cell i) W K) (K \ X) g := by
  have w := (v.place j).regard (Set.union_assoc Z W X)
  refine { w with sub := ?_, under := ?_, gates := ?_, columns := ?_ }
  · exact fun x m => ⟨w.sub m,(v.sub j m).2⟩
  · rintro x (m | ⟨t,no⟩)
    · exact w.under (.inl m)
    by_cases k : x ∈ K
    · have hx : x ∈ X := by_contra fun off => no ⟨k,off⟩
      exact (tw.place j).under (.inl (v.paid hx))
    exact w.under (.inr ⟨t,k⟩)
  · rintro _ ⟨x,rfl⟩
    exact ⟨w.gates ⟨x,rfl⟩,fun hx =>
      (tw.place j).under (.inl (v.paid hx)) (a.gate_core g he ed x)⟩
  exact fun x y m => ⟨w.columns x m,fun hx => Set.disjoint_left.mp (v.clear j x) hx m⟩

/-- The chords of the strip miss each cell and its columns. -/
theorem aside (b : Base t G S Z A cell net i W K H) {w n' d' : ℕ}
    (small : (W ∪ X).ncard ≤ w) (wide : n' ≤ n₂) (long : d' ≤ d₂) (j : Fin 2) :
    Aside a (v.next b small wide long).press (v.C j) (tw.col j ∘ v.pick j) (v.base j) e
      tw.rungs tw.arm where
  cell p hp B sub := (tw.aside j).cell p hp B (sub.trans fun _ m => (v.sub j m).1)
  arms p hp x := ((tw.aside j).arms p hp (v.pick j x)).mono_right
    (private_mono a.U (Nat.succ_le_succ (v.later j)) _)

/-- Both cells are separated by the parallel chords. -/
theorem parted (b : Base t G S Z A cell net i W K H) (he : 1 ≤ e) (ed : e ≤ d)
    {w n' d' : ℕ} (small : (W ∪ X).ncard ≤ w) (wide : n' ≤ n₂) (long : d' ≤ d₂)
    (two : 2 ≤ d₂) :
    Parted a (v.next b small wide long).press ((v.next b small wide long).act 0)
      ((v.next b small wide long).act 1) (tw.col 0 ∘ v.pick 0) (tw.col 1 ∘ v.pick 1)
      (v.base 0) (v.base 1) e g tw.v (tw.band.x ∘ tw.pick) (tw.band.y ∘ tw.pick) tw.arm where
  first := v.placed_in he ed 0
  second := v.placed_in he ed 1
  apart := v.apart
  tail₁ := v.column_miss ed (two.trans (v.depth 0)) (by decide)
  tail₂ := v.column_miss ed (two.trans (v.depth 1)) (by decide)
  mono₁ := (tw.mono 0).comp (v.inc 0)
  mono₂ := (tw.mono 1).comp (v.inc 1)
  inc := tw.band.first.comp tw.inc
  dec := tw.down.comp_strictMono tw.inc
  lead _ _ := tw.lead _ _
  mid _ _ := tw.mid _ _
  back _ _ := tw.back _ _
  routes := tw.arms
  aside₁ := v.aside b small wide long 0
  aside₂ := v.aside b small wide long 1

end Rooms

#print axioms Press.only
#print axioms revise_updated
#print axioms Rooms.assign
#print axioms Rooms.install
#print axioms Rooms.genuine
#print axioms Rooms.carried
#print axioms Rooms.next
#print axioms Rooms.next_lift
#print axioms Rooms.placed_in
#print axioms Rooms.parted
end GNRS.Tiles
