import Proofs.Combinatorics.GNRSJoiningEdges
import Proofs.Combinatorics.GNRSJoiningMiddle
import Proofs.Combinatorics.GNRSJoiningGlue
import Proofs.Combinatorics.GNRSJoiningShrink
import Proofs.Combinatorics.GNRSCappingFar

/-!
# The two surfaces around a second strip

The near surface contains both disks up to the rows where the strip ends,
and the strip. The far surface contains the disks beyond two later rows
and the prolonged middle part of the strip. Both have one opening in place
of two, and one more surface parameter than before.
-/

noncomputable section
open scoped Classical
namespace GNRS.Flat
open SimpleGraph Disc Set Strip Function List Column Channel Tiles Depth.Strip Depth
  Depth.Surface
open Depth.Surface.System (revise)
open Steiner (internal)

universe u
variable {V : Type u} [Fintype V] {E₂ : SimpleGraph V} {T₂ Z S : Set V} {q m : ℕ}
  {p : Fin q → List V} {i₀ : Fin q} {r₀ : Fin 2 → List V} {n d n' d' a c a' c' l k w₀ : ℕ}
  {A₀ : Active E₂ T₂ Z (r₀ 0) n d} {A₁ : Active E₂ T₂ Z (r₀ 1) n' d'}
  {D₀ : Column.Rotation A₀.P} {D₁ : Column.Rotation A₁.P}

namespace ThreeCuts.Second
variable {b : ThreeCuts (internal E₂ T₂) Z A₀.K (nodes A₀.L) D₀ A₀.U a c l}
  {b' : ThreeCuts (internal E₂ T₂) Z A₁.K (nodes A₁.L) D₁ A₁.U a' c' l}
  {σ : b.Second b' k w₀}

/-- The strip meets each disk in its own side. -/
theorem sides (σ : b.Second b' k w₀) (dis : Disjoint A₀.K A₁.K) :
    b.active.core ∩ σ.patch = nodes (Depth.segment σ.box.a σ.box.U σ.box.b) ∧
    σ.patch ∩ b'.active.core = nodes (Depth.segment σ.box.c σ.box.O σ.box.r) := by
  obtain ⟨M,-,s⟩ := σ.order
  obtain ⟨N,-,t⟩ := σ.order'
  have part (x y : V) (X Y : List V) :
      nodes (Depth.segment x X y) ⊆ nodes (Depth.Strip.two x X y Y) := by
    intro z; simp [Depth.segment,Depth.Strip.two]; tauto
  exact split_mouth dis σ Set.Subset.rfl σ.meet ((part _ _ _ _).trans s.vertices.symm.subset)
    ((part _ _ _ _).trans t.vertices.symm.subset)

theorem patch_sub {σ : b.Second b' k w₀} (fr : σ.Framed) : σ.patch ⊆ T₂ := fun _ h => by
  obtain ⟨y,e⟩ := patch_live fr A₀.robust A₁.robust h
  exact e.2.1

/-- The opening of the near surface. -/
abbrev outerRim (σ : b.Second b' k w₀) (M N : List V) : List V :=
  Depth.Strip.two σ.box.b ((M ++ σ.box.a :: σ.Y.reverse) ++ σ.box.r :: N) σ.box.c σ.X.reverse

theorem near_surface (σ : b.Second b' k w₀) (fr : σ.Framed) (dis : Disjoint A₀.K A₁.K)
    (s : Surface S (Set.range r₀ ∪ others p i₀) m) (o : Perimeters p)
    (win : Window S T₂ (Set.range r₀) (others p i₀)) (u₀ : A₀.Cuts D₀) (u₁ : A₁.Cuts D₁)
    {M N : List V}
    (hM : Same (A₀.U.wheel (a+c)).rim (Depth.Strip.two σ.box.a σ.box.U σ.box.b M))
    (hN : Same (A₁.U.wheel (a'+c')).rim (Depth.Strip.two σ.box.c σ.box.O σ.box.r N)) :
    Perimeters (revise {i₀} p (fun _ : Fin 1 => σ.outerRim M N)) ∧
    ∃ B : Surface (S ∪ b.active.core ∪ b'.active.core ∪ σ.patch)
        (Set.range (revise {i₀} p (fun _ : Fin 1 => σ.outerRim M N))) (m+1),
      ∀ x y, B.Edge x y ↔ ((s.Edge x y ∨ (b.active.sheet A₀.robust).graph.Adj x y) ∨
        (b'.active.sheet A₁.robust).graph.Adj x y) ∨
        (tile σ.net σ.patch (σ.box.box σ.X σ.Y).rim).Adj x y := by
  have := b.depth
  have := b'.depth
  have := b.pos
  have := b'.pos
  obtain ⟨_,disk⟩ := σ.ladder.patch
  have row : Row (tile σ.net σ.patch (σ.box.box σ.X σ.Y).rim) σ.patch σ.box.a σ.box.U σ.box.b
      σ.X σ.box.c σ.box.O σ.box.r σ.Y := Row.single disk
  have sub : σ.patch ⊆ T₂ := patch_sub fr
  have got := pair_glue s o win (u₀.layer (a+c) (by omega) (by omega) b.active).1.swap
    (u₁.layer (a'+c') (by omega) (by omega) b'.active).1.swap (fun _ h => A₀.sub h.1)
    (fun _ h => A₁.sub h.1) (cores_apart dis b b') hM hN sub (σ.sides dis).1
    (by rw [Set.inter_comm]; exact (σ.sides dis).2) row
  have e : Depth.Strip.four σ.box.b M σ.box.a σ.Y.reverse σ.box.r N σ.box.c σ.X.reverse =
      σ.outerRim M N := by simp [Depth.Strip.two,Depth.Strip.four]
  rwa [e] at got

variable {i j r r' : ℕ} {h : Halo (internal E₂ T₂) Z A₀.K (nodes A₀.L) D₀ (A₀.U.wheel r).rim}
  {h' : Halo (internal E₂ T₂) Z A₁.K (nodes A₁.L) D₁ (A₁.U.wheel r').rim}

/-- The prolonged middle part of the strip. -/
def beamSet (E : σ.Cut i j) (f : First E h A₀.robust) (f' : Last E h' A₁.robust) : Set V :=
  f.near ∪ E.B ∪ f'.near
def beamGraph (E : σ.Cut i j) (f : First E h A₀.robust) (f' : Last E h' A₁.robust) :
    SimpleGraph V := f.nearG ⊔ tile σ.net E.B E.middleBox.rim ⊔ f'.nearG

theorem near_core {E : σ.Cut i j} (f : First E h A₀.robust) : f.near ⊆ b.active.core :=
  fun _ m => (f.cover.subset (.inl m)).1
theorem near_core' {E : σ.Cut i j} (f' : Last E h' A₁.robust) : f'.near ⊆ b'.active.core :=
  fun _ m => (f'.cover.subset (.inl m)).1

/-- Beyond the later rows there is nothing of the strip. -/
theorem deep_off (σ : b.Second b' k w₀) (o : Oriented A₀.U r h) (ar : a+c < r) (rd : r ≤ d) :
    Disjoint h.core σ.patch := by
  have := b.pos
  have s := o.strict b.nest b.mid (by omega) ar rd
  exact Set.disjoint_left.mpr fun x m t => (s m).2 (σ.on_upper t (s m).1)
theorem deep_off' (σ : b.Second b' k w₀) (o : Oriented A₁.U r' h') (ar : a'+c' < r')
    (rd : r' ≤ d') : Disjoint h'.core σ.patch := by
  have := b'.pos
  have s := o.strict b'.nest b'.mid (by omega) ar rd
  exact Set.disjoint_left.mpr fun x m t => (s m).2 (σ.on_lower t (s m).1)

theorem far_surface (fr : σ.Framed) (dis : Disjoint A₀.K A₁.K) (pos : 0 < k)
    (s : Surface S (Set.range r₀ ∪ others p i₀) m) (o : Perimeters p)
    (win : Window S T₂ (Set.range r₀) (others p i₀)) (u₀ : A₀.Cuts D₀) (u₁ : A₁.Cuts D₁)
    (v : Oriented A₀.U r h) (v' : Oriented A₁.U r' h') (ar : a+c < r) (ar' : a'+c' < r')
    (rd : r < d) (rd' : r' < d')
    (E : σ.Cut i j) (f : First E h A₀.robust) (f' : Last E h' A₁.robust) :
    Perimeters (revise {i₀} p (fun _ : Fin 1 => loopRim E f f')) ∧
    ∃ B : Surface (S ∪ h.core ∪ h'.core ∪ beamSet E f f')
        (Set.range (revise {i₀} p (fun _ : Fin 1 => loopRim E f f'))) (m+1),
      ∀ x y, B.Edge x y ↔ ((s.Edge x y ∨ (h.sheet A₀.robust).graph.Adj x y) ∨
        (h'.sheet A₁.robust).graph.Adj x y) ∨ (beamGraph E f f').Adj x y := by
  have apart := cores_apart dis b b'
  have pa := b.pos
  have pa' := b'.pos
  have core : h.core ⊆ b.active.core := fun x m => (v.strict b.nest b.mid (by omega) ar rd.le m).1
  have core' : h'.core ⊆ b'.active.core :=
    fun x m => (v'.strict b'.nest b'.mid (by omega) ar' rd'.le m).1
  have psub : σ.patch ⊆ T₂ := patch_sub fr
  have sub : beamSet E f f' ⊆ T₂ := by
    rintro x ((m | m) | m)
    · exact A₀.sub (near_core f m).1
    · exact psub (E.middle_sub m)
    exact A₁.sub (near_core' f' m).1
  -- The two ends of the prolonged strip lie on the later rows.
  have one : h.core ∩ beamSet E f f' = nodes (Depth.segment f.i f.short f.j) := by
    rw [← f.low]
    ext x
    constructor
    · rintro ⟨m,(t | t) | t⟩
      · exact ⟨t,m⟩
      · exact (Set.disjoint_left.mp (σ.deep_off v ar rd.le) m (E.middle_sub t)).elim
      exact (Set.disjoint_left.mp apart (core m) (near_core' f' t)).elim
    exact fun ⟨t,m⟩ => ⟨m,.inl (.inl t)⟩
  have next : h'.core ∩ beamSet E f f' = nodes (Depth.segment f'.i f'.short f'.j) := by
    rw [← f'.low]
    ext x
    constructor
    · rintro ⟨m,(t | t) | t⟩
      · exact (Set.disjoint_left.mp apart (near_core f t) (core' m)).elim
      · exact (Set.disjoint_left.mp (σ.deep_off' v' ar' rd'.le) m (E.middle_sub t)).elim
      exact ⟨t,m⟩
    exact fun ⟨t,m⟩ => ⟨m,.inr t⟩
  obtain ⟨-,⟨mu,ml⟩,-⟩ := mouths E dis pos
  obtain ⟨_,_,_,-,disk,-⟩ := E.patches
  -- The forks and the middle part meet in the mouths of the forks.
  have wu : nodes (Depth.segment f.u f.middle f.v) ⊆
      nodes (Depth.segment (σ.pin true i) E.U₁ (σ.pin true j)) := by
    intro x m
    have : x ∈ E.U₁ := f.mouth.symm ▸ by simp [Depth.segment] at m ⊢; tauto
    simp [Depth.segment,this]
  have wl : nodes (Depth.segment f'.u f'.middle f'.v) ⊆
      nodes (Depth.segment (σ.pin false j) E.O₁ (σ.pin false i)) := by
    intro x m
    have : x ∈ E.O₁ := f'.mouth.symm ▸ by simp [Depth.segment] at m ⊢; tauto
    simp [Depth.segment,this]
  have a₁ : f.near ∩ E.B = nodes (Depth.segment f.u f.middle f.v) := by
    apply Set.Subset.antisymm
    · exact fun x m => f.top.subset ⟨m.1,σ.on_upper (E.middle_sub m.2) (near_core f m.1)⟩
    exact fun x m => ⟨(f.top.symm.subset m).1,(mu.symm.subset (wu m)).2⟩
  have a₂ : E.B ∩ f'.near = nodes (Depth.segment f'.u f'.middle f'.v) := by
    apply Set.Subset.antisymm
    · exact fun x m => f'.top.subset ⟨m.2,σ.on_lower (E.middle_sub m.1) (near_core' f' m.2)⟩
    exact fun x m => ⟨(ml.symm.subset (wl m)).1,(f'.top.symm.subset m).1⟩
  have row := f.bridge f' disk a₁ a₂ (apart.mono (near_core f) (near_core' f'))
  obtain ⟨per,B,ed⟩ := pair_glue s o win
    (u₀.layer r (by omega) rd h).1.swap (u₁.layer r' (by omega) rd' h').1.swap
    (fun _ m => A₀.sub m.1) (fun _ m => A₁.sub m.1) (apart.mono core core') f.inner f'.inner
    sub one next row
  -- Read the new opening as the inner rim of the ring.
  have same := revise_same (f := p) (i := i₀)
    (f.rim_same f' (a := σ.pin true i) (b := σ.pin true j) (c := σ.pin false j)
      (d := σ.pin false i) (Q := E.Q) (R := E.P.reverse)).symm
  obtain ⟨B',ed'⟩ := same_surface B same
  exact ⟨same_perimeters per same,B',fun x y => (ed' x y).trans (ed x y)⟩

#print axioms sides
#print axioms near_surface
#print axioms far_surface
end ThreeCuts.Second
end GNRS.Flat
