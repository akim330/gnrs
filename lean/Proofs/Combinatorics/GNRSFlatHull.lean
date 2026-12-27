import Proofs.Combinatorics.GNRSFlatLayers

/-!
# Neighborhoods attached to a clean window

Expand a set of marked vertices by the unmarked components attached to
it. All external neighbors of the expanded set, apart from deleted
vertices, are marks. The packing theorem confines these neighbors to
the next buffer layer.
-/

namespace GNRS.Flat
open SimpleGraph Disc

variable {V ι : Type*} {G : SimpleGraph V} {T Z U W : Set V}
  {x y z : V} {d l m : ℕ} {i j : ι}

/-- Reach the unmarked components attached to x, including x itself. -/
def Arm (G : SimpleGraph V) (T Z : Set V) (x y : V) : Prop :=
  ∃ U : Set V, (G.induce U).Connected ∧ x ∈ U ∧ y ∈ U ∧ Disjoint U Z ∧
    ∀ z ∈ U, z ∈ T → z = x

/-- The hull of the marks W after removing Z. -/
def hull (G : SimpleGraph V) (T Z W : Set V) := {y | ∃ x ∈ W, Arm G T Z x y}

theorem Arm.start (h : Arm G T Z x y) : x ∉ Z := by
  obtain ⟨_,_,hx,_,free,_⟩ := h
  exact Set.disjoint_left.mp free hx

theorem Arm.end_out (h : Arm G T Z x y) : y ∉ Z := by
  obtain ⟨_,_,_,hy,free,_⟩ := h
  exact Set.disjoint_left.mp free hy

theorem Arm.unique (h : Arm G T Z x y) (hy : y ∈ T) : y = x := by
  obtain ⟨_,_,_,mem,_,mark⟩ := h
  exact mark _ mem hy

theorem Arm.step (h : Arm G T Z x y) (free : z ∉ Z) (unmarked : z ∉ T)
    (e : G.Adj y z) : Arm G T Z x z := by
  obtain ⟨U,conn,hx,hy,s,marks⟩ := h
  refine ⟨insert z U,insert_connected conn hy e.symm,.inr hx,.inl rfl,
    Set.disjoint_insert_left.mpr ⟨free,s⟩,?_⟩
  rintro a (rfl | mem) marked
  · exact (unmarked marked).elim
  exact marks _ mem marked

theorem mem_hull (G : SimpleGraph V) (T : Set V) (hx : x ∈ W) (free : x ∉ Z) :
    x ∈ hull G T Z W :=
  ⟨x,hx,{x},point G x,rfl,rfl,Set.disjoint_singleton_left.mpr free,
    fun _ eq _ => eq⟩

theorem hull_free (G : SimpleGraph V) (T Z W : Set V) : Disjoint (hull G T Z W) Z :=
  Set.disjoint_left.mpr (fun _ ⟨_,_,a⟩ => a.end_out)

theorem hull_mono (G : SimpleGraph V) (T Z : Set V) (sub : U ⊆ W) :
    hull G T Z U ⊆ hull G T Z W :=
  fun _ ⟨x,hx,a⟩ => ⟨x,sub hx,a⟩

theorem hull_marked (h : y ∈ hull G T Z W) (hy : y ∈ T) : y ∈ W := by
  obtain ⟨x,hx,a⟩ := h
  exact (a.unique hy).symm ▸ hx

theorem hull_union (G : SimpleGraph V) (T Z U W : Set V) :
    hull G T Z (U ∪ W) = hull G T Z U ∪ hull G T Z W := by
  ext x
  constructor
  · rintro ⟨y,h,a⟩
    exact h.imp (fun u => ⟨y,u,a⟩) (fun w => ⟨y,w,a⟩)
  exact fun h => h.elim (fun u => hull_mono G T Z Set.subset_union_left u)
    (fun w => hull_mono G T Z Set.subset_union_right w)

/-- A connected marked band has a connected hull. -/
theorem hull_conn (conn : (G.induce W).Connected) (free : Disjoint W Z) :
    (G.induce (hull G T Z W)).Connected := by
  obtain ⟨x,hx⟩ := Disc.inhabited conn
  have sub : W ⊆ hull G T Z W := fun _ h => mem_hull G T h (Set.disjoint_left.mp free h)
  apply Via.gather (sub hx)
  rintro y ⟨a,ha,U,c,u,v,h,m⟩
  have su : U ⊆ hull G T Z W := fun _ w => ⟨a,ha,U,c,u,w,h,m⟩
  exact (Via.along conn sub hx ha).trans (Via.along c su u v)

namespace Windows

variable {A : Windows T ι}

theorem Isolated.meet (h : A.Isolated G Z i) (hx : x ∈ A.core i)
    (hy : y ∈ T) (ax : Arm G T Z x z) (ay : Arm G T Z y z) : y ∈ A.box i := by
  by_contra outside
  obtain ⟨U,cu,xu,zu,du,mu⟩ := ax
  obtain ⟨W,cw,yw,zw,dw,mw⟩ := ay
  apply h.2 (x := x) (y := y) (U := U ∪ W) _ (Set.disjoint_union_left.mpr ⟨du,dw⟩)
  refine ⟨hx,hy,outside,induce_union_connected cu.preconnected cw.preconnected ⟨z,zu,zw⟩,
    .inl xu,.inr yw,?_⟩
  rintro t (tu | tw) mt
  · exact .inl (mu _ tu mt)
  exact .inr (mw _ tw mt)

/-- All edges from the hull of the core to the outside, except those
hitting Z, end at marks of the buffer. -/
theorem Isolated.exit (h : A.Isolated G Z i) (hx : x ∈ hull G T Z (A.core i))
    (e : G.Adj x y) (free : y ∉ Z) (out : y ∉ hull G T Z (A.core i)) :
    y ∈ A.box i ∧ y ∈ T ∧ y ∉ A.core i := by
  obtain ⟨a,ha,ax⟩ := hx
  have mark : y ∈ T := by_contra fun n => out ⟨a,ha,ax.step free n e⟩
  refine ⟨?_,mark,fun h => out (mem_hull G T h free)⟩
  by_contra outside
  obtain ⟨U,c,u,v,d,m⟩ := ax
  apply h.2 (x := a) (y := y) (U := insert y U) _ (Set.disjoint_insert_left.mpr ⟨free,d⟩)
  refine ⟨ha,mark,outside,insert_connected c v e.symm,.inr u,.inl rfl,?_⟩
  rintro z (rfl | hz) mz
  · exact .inr rfl
  exact .inl (m _ hz mz)

end Windows

namespace Layers

variable {A : Layers T ι d}

/-- Different expanded windows are disjoint. -/
theorem Clean.apart (h : A.Clean G Z i) (ij : i ≠ j) (hl : l < d) :
    Disjoint (hull G T Z (A.zone l i)) (hull G T Z (A.zone d j)) := by
  apply Set.disjoint_left.mpr
  rintro v ⟨a,ha,ax⟩ ⟨b,hb,by'⟩
  have mem := (h.guard l hl).meet ha (A.marked j hb) ax by'
  exact Set.disjoint_left.mp (A.apart i j ij) (A.mono hl le_rfl _ mem) hb

/-- Every path leaving the expanded window hits the next marked
layer. This includes paths through arbitrary unmarked components. -/
theorem Clean.step (h : A.Clean G Z i) (hl : l < d)
    (conn : (G.induce W).Connected) (free : Disjoint W Z)
    (start : x ∈ W) (hx : x ∈ hull G T Z (A.zone l i))
    (stop : y ∈ W) (hy : y ∉ hull G T Z (A.zone l i)) :
    ∃ z ∈ W, z ∈ A.zone (l+1) i \ A.zone l i := by
  by_contra! bad
  apply hy
  apply propagate (P := fun v => v ∈ hull G T Z (A.zone l i)) conn start hx _ stop
  intro u _ v hv e hu
  by_contra outside
  have out := (h.guard l hl).exit hu e (Set.disjoint_left.mp free hv) outside
  exact bad v hv ⟨out.1,out.2.2⟩

#print axioms Clean.apart
#print axioms Clean.step

end Layers
end GNRS.Flat
