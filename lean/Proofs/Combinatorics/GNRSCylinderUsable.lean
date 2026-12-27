import Proofs.Combinatorics.GNRSCylinderColumn
import Proofs.Combinatorics.GNRSRouteScreen

/-!
# Real radial paths on the exterior side

Every path stops at its first vertex on the terminal circuit.
All earlier blocks and intervening radial interiors are strictly
on the exterior side. No virtual rim edges are used.
-/

noncomputable section
open scoped Classical
namespace GNRS.Flat
open SimpleGraph Disc Set Round Depth

variable {V : Type*} {n p d t a : ℕ} {G H P : SimpleGraph V} {D K S C Z R : Set V}
  {f : Fin p → V} {x y z : V} {i j k : Fin n} {r s : ℕ}
  {F : Set (List V)}

variable [Fintype V] {D₀ : Column.Rotation P} {L : List V} {σ : ℤ}

namespace Oriented
open Channel
variable {U : Channel P n d} {b q : ℕ}
  {h : Halo G Z K R D₀ (U.wheel b).rim}
  (u : Nest G Z K R D₀ U) (o : Oriented U b h)

include u in
lemma contained (ar : 1 ≤ r) (sd : s ≤ d) (i : Fin n) :
    U.column r s i ⊆ K \ R := by
  rintro x ⟨q,rq,qs,m|m⟩
  · exact u.near q (by omega) (by omega) ((U.wheel q).sub _ m)
  exact u.mid q (by omega) (by omega) _ m

include o in
lemma toward (bd : b ≤ d) (sb : s ≤ b) (i : Fin n) :
    Drum.AtSide h.index (U.column r s i) h.sign := by
  rintro x ⟨q,_,qs,m|m⟩
  · exact o.before _ (by omega) _ ((U.wheel q).sub _ m)
  exact o.inward bd (by omega) i _ m

include u o in
lemma after_core (hb : 0 < b) (sd : s ≤ d) (i : Fin n) :
    U.column b s i ⊆ h.core := by
  rintro x ⟨q,bq,qs,m|m⟩
  · exact o.behind u hb bq (by omega) ((U.wheel q).sub _ m)
  exact o.mid_core u hb bq (by omega) _ m

include u o in
lemma column_edge (ar : 1 ≤ r) (sb : s ≤ b) (bd : b ≤ d)
    (m : x ∈ U.column r s i) (e : P.Adj x y) : h.rest.Adj x y :=
  h.use (o.toward bd sb i) (contained u ar (sb.trans bd) i) m e

include u o in
lemma usable (ar : 1 ≤ r) (rs : r < s) (sb : s ≤ b) (bd : b ≤ d) (i : Fin n) :
    (h.rest.induce (U.column r s i)).Connected :=
  (U.column_conn rs (sb.trans bd) i).mono
    (fun x _ e => o.column_edge u ar sb bd x.property e)

include u o in
lemma path_conn (ha : 1 ≤ a) (ab : a < b) (bd : b ≤ d) (i : Fin n) :
    (h.rest.induce (U.privatePath a b i)).Connected := by
  obtain ⟨z,m,e⟩ := U.enter ab bd i
  exact insert_connected (o.usable u ha ab le_rfl bd i) m
    (o.column_edge u ha le_rfl bd m e.symm).symm

include u o in
lemma ring_conn (hr : 1 ≤ r) (rb : r < b) (bd : b ≤ d) :
    (h.rest.induce (nodes (U.wheel r).rim)).Connected :=
  (U.wheel r).circuit.connected.mono
    (fun x _ e => h.use (o.before r rb) (u.near _ hr (rb.le.trans bd)) x.property e)

include u o in
/-- This entire interval, including edges between different
columns, is available for the annulus minor construction. -/
lemma band_edge (ha : 1 ≤ a) (ab : a+q < b) (bd : b ≤ d)
    (m : x ∈ U.band a q) (e : P.Adj x y) : h.rest.Adj x y := by
  rcases m with ⟨r,l,s,m⟩|⟨r,l,s,j,m⟩
  · exact h.use (o.before r (by omega)) (u.near _ (by omega) (by omega)) m e
  exact h.use (o.inward bd (by omega) j) (u.mid _ (by omega) (by omega) j) m e

include u o in
lemma band_core (hb : 1 ≤ b) (bd : b+q ≤ d) : U.band b q ⊆ h.core := by
  rintro x (⟨r,l,s,m⟩|⟨r,l,s,j,m⟩)
  · exact o.behind u hb l (by omega) m
  exact o.mid_core u hb l (by omega) j m

#print axioms contained
#print axioms toward
#print axioms after_core
#print axioms column_edge
#print axioms usable
#print axioms path_conn
#print axioms ring_conn
#print axioms band_edge
#print axioms band_core

end Oriented
end GNRS.Flat
