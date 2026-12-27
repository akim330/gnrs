import Proofs.Combinatorics.GNRSPartingInside

/-!
# Cutting one row farther out

A separator of two rings is found at a row r, in some rotation of the
ring. The protected cell is cut at row r+1, in a rotation for which the
outer part is known to be a biconnected ring. Its core lies in the core
of the first cut, whatever the two rotations are. A path which ends on
row r can be continued to row r+1 and stopped where it first meets the
new core.
-/

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph Disc Column Depth Depth.Surface Round Flat Steiner Set

universe u
variable {V : Type u} [Fintype V] {E : SimpleGraph V} {M : List V} {T Z C : Set V}
  {n d r k : ℕ}

namespace Active
variable (a : Active E T Z M n d) {D D₀ : Rotation a.P}
  {l : Halo (internal E T) Z a.K (nodes a.L) D₀ (a.U.wheel r).rim}
  {h : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel k).rim}

/-- The core of a cut misses all earlier rows. -/
theorem core_free (o : Oriented a.U k h) {s : ℕ} (sk : s < k) :
    Disjoint h.core (nodes (a.U.wheel s).rim) :=
  Set.disjoint_right.mpr fun _ m => h.free (o.before s sk) m

/-- A later core lies in an earlier one, even for different rotations. -/
theorem core_mono (b : a.Cuts D) (o : Oriented a.U k h) (v : Oriented a.U r l)
    (hr : 1 ≤ r) (rk : r < k) (kd : k < d) : h.core ⊆ l.core := by
  obtain ⟨_,two⟩ := b.layer k (by omega) kd h
  have conn : (a.P.induce h.core).Connected := two.1.mono fun _ _ e => by
    rcases (h.sheet_adj a.robust).mp e with t|t
    · exact t.1
    exact t.elim (fun t => h.cycle.edge t) fun t => (h.cycle.edge t).symm
  obtain ⟨x,hx⟩ := Disc.inhabited (a.U.wheel k).circuit.connected
  exact (l.stay_core a.robust conn (a.core_free o rk) (h.rim hx)
    (v.behind (a.nested D₀) hr rk.le kd.le hx)).1

omit [Fintype V] in
/-- Ring paths are paths of the cell. -/
theorem ring_via {A : Set V} {x y : V} (c : (a.P.induce A).Connected) (sub : A ⊆ C)
    (hx : x ∈ A) (hy : y ∈ A) : Via E C x y :=
  ⟨A,sub,c.mono fun _ _ e => (a.real e).1,hx,hy⟩

/-- Row r is joined to row r+1 inside the core at row r. -/
theorem one_row (v : Oriented a.U r l) (hr : 1 ≤ r) (rd : r < d) (keep : l.core ⊆ C)
    {u : V} (hu : u ∈ (a.U.wheel r).rim) : ∃ w ∈ nodes (a.U.wheel (r+1)).rim, Via E C u w := by
  let j : Fin n := ⟨0,by have := (a.U.wheel 0).count; omega⟩
  have first := ((a.U.wheel r).line j).start
  have rows : nodes (a.U.wheel r).rim ⊆ C :=
    (v.behind (a.nested D₀) hr le_rfl rd.le).trans keep
  have last := a.U.stop_rim (show 1 ≤ r+1 by omega) (show r+1 ≤ d by omega) j
  have path : a.U.privatePath r (r+1) j ⊆ C := by
    rintro x (rfl|⟨s,rs,sr,m|m⟩)
    · exact keep (v.behind (a.nested D₀) hr (by omega) (by omega) last)
    · exact keep (v.behind (a.nested D₀) hr rs (by omega) ((a.U.wheel s).sub j m))
    exact keep (v.mid_core (a.nested D₀) hr rs (by omega) j m)
  exact ⟨_,last,(a.ring_via (a.U.wheel r).circuit.connected rows hu
    ((a.U.wheel r).sub j first)).trans
      (a.ring_via (a.U.private_conn (by omega) (by omega) j) path
        (.inr ⟨r,le_rfl,by omega,.inl first⟩) (.inl rfl))⟩

/-- A path of live vertices which starts outside the core and ends on its
rim has a part which meets the core only in its rim. -/
theorem first_rim (live : Disjoint C Z) (sub : C ⊆ T) {y u : V}
    (out : y ∉ h.core) (hu : u ∈ (a.U.wheel k).rim) (p : Via E C y u) :
    ∃ w ∈ nodes (a.U.wheel k).rim, ∃ Q ⊆ C, (E.induce Q).Connected ∧ y ∈ Q ∧ w ∈ Q ∧
      Q ∩ h.core ⊆ nodes (a.U.wheel k).rim := by
  let F := {x ∈ C | x ∈ h.core → x ∈ (a.U.wheel k).rim}
  suffices s : ∃ w ∈ nodes (a.U.wheel k).rim, Via E F y w by
    obtain ⟨w,hw,Q,q,c,my,mw⟩ := s
    exact ⟨w,hw,Q,fun _ m => (q m).1,c,my,mw,fun _ m => (q m.1).2 m.2⟩
  by_contra no
  obtain ⟨A,sa,c,hy,ha⟩ := p
  refine no ⟨u,hu,?_⟩
  refine Disc.propagate (P := fun x => Via E F y x) c hy
    (Via.refl E ⟨sa hy,fun t => (out t).elim⟩) (fun x hx w hw e prev => ?_) ha
  refine prev.step ⟨sa hw,fun core => by_contra fun off => ?_⟩ e
  -- Otherwise the path enters the core at w by an edge of the ring.
  have dead : x ∉ Z := Set.disjoint_left.mp live (sa hx)
  have edge := a.casing.full core.1 (h.near core).2 dead ⟨e.symm,sub (sa hw),sub (sa hx)⟩
  exact no ⟨x,prev.finish.2 (h.core_step core off edge),prev⟩

#print axioms core_free
#print axioms core_mono
#print axioms ring_via
#print axioms one_row
#print axioms first_rim
end Active
end GNRS.Tiles
