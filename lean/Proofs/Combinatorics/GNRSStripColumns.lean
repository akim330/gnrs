import Proofs.Combinatorics.GNRSStripGateway
import Proofs.Combinatorics.GNRSCylinderEnvelope

/-!
# A surviving radial route to an outgoing gate

The outgoing gate is the first vertex of the next radial path.
To reach it from a surviving inner wheel, take a complete column
up to its incoming gate and the last block of the active wheel.
Other disjoint cuts do not change these edges.
-/

noncomputable section
namespace GNRS.Flat
open SimpleGraph Disc Set Strip

variable {V : Type*} [Fintype V] {G H P P' : SimpleGraph V}
    {Z K R J S D X Y : Set V} {D₀ : Column.Rotation P} {D₁ : Column.Rotation P'}
    {n d a c n' d' a' c' k r : ℕ} {U : Channel P n d} {T : Channel P' n' d'}
    {L L' : List V} {x y : V}


namespace Halo
variable {l : Halo G Z K R D₀ L} {j : Halo G Z J S D₁ L'}

/-- A restriction of the society which retains every edge at
its own collar. This accommodates simultaneous cuts. -/
structure Local (l : Halo G Z K R D₀ L) (H : SimpleGraph V) : Prop where
  sub : H ≤ l.rest
  keep : ∀ ⦃x y⦄, x ∈ K → l.rest.Adj x y → H.Adj x y

theorem local_inf (l : Halo G Z K R D₀ L) (j : Halo G Z J S D₁ L') (dis : Disjoint K J) :
    l.Local (l.rest ⊓ j.rest) := by
  refine ⟨inf_le_left,?_⟩
  intro x y m e
  have off : x ∉ j.core := fun a => Set.disjoint_left.mp dis m a.1
  exact ⟨e,j.outside_edge off e.1.1 e.2.1 e.2.2⟩

lemma Local.conn (b : l.Local H) (s : X ⊆ K) (conn : (l.rest.induce X).Connected) :
    (H.induce X).Connected :=
  conn.mono fun v _ e => b.keep (s v.property) e

lemma Local.rim (b : l.Local H) : (H.induce (nodes L)).Connected :=
  b.conn (fun _ m => (l.rim m).1) l.circuit.connected

#print axioms Local
#print axioms local_inf
#print axioms Local.conn
#print axioms Local.rim
end Halo

namespace Oriented
variable {l : Halo G Z K R D₀ (U.wheel a).rim}
  (u : Nest G Z K R D₀ U) (v : Oriented U a l) (kept : l.Local H)
include u v kept

theorem column_gate (hr : 1 ≤ r) (ra : r < a) (ad : a < d)
    (free : Disjoint (nodes (U.wheel r).rim) D) (hx : x ∈ (U.wheel r).rim)
    (i : Fin n) (off : Disjoint (U.column 1 (a+1) i) D) :
    Via H Dᶜ x (U.start a i) := by
  have near := u.near r hr (by omega)
  have row := kept.conn (near.trans Set.sdiff_subset) (v.ring_conn u hr ra ad.le)
  have inside : U.privatePath 1 a i ⊆ U.column 1 (a+1) i := by
    rintro z (rfl|⟨s,q,t,m⟩)
    · exact ⟨a,by omega,by omega,.inl (U.stop_block (by omega) ad.le i)⟩
    exact ⟨s,q,by omega,m⟩
  have sub := (contained u le_rfl ad i).trans Set.sdiff_subset
  have leg := kept.conn (inside.trans sub) (v.path_conn u le_rfl (by omega) ad.le i)
  have block : nodes ((U.wheel a).block i) ⊆ U.column 1 (a+1) i :=
    fun _ m => ⟨a,by omega,by omega,.inl m⟩
  have end' := kept.conn (block.trans sub) (((U.wheel a).restrictTo l.circuit).line i).conn
  have pt := ((U.wheel r).line i).start
  have clear : U.column 1 (a+1) i ⊆ Dᶜ := fun _ m => Set.disjoint_left.mp off m
  refine (Via.along row (fun _ m => Set.disjoint_left.mp free m) hx
    ((U.wheel r).sub _ pt)).trans ((Via.along leg (inside.trans clear)
      (.inr ⟨r,hr,ra,.inl pt⟩) (.inl rfl)).trans ?_)
  exact Via.along end' (block.trans clear) (U.stop_block (by omega) ad.le i) (U.first a ad i)

#print axioms column_gate
end Oriented
end GNRS.Flat
