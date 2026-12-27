import Proofs.Combinatorics.GNRSLiftTail
import Proofs.Combinatorics.GNRSSurgeryState
import Proofs.Combinatorics.GNRSChannelRingReserve
import Proofs.Combinatorics.GNRSChannelAnnulusAssign

/-!
# Moving a whole transaction to a later row

A transaction ends on the gates of row b+1. Every end is continued along
its own column to the gates of a later row c. The labels do not change.
All paths are moved together, so nothing is lost from the crooked
transaction when a strip is taken from only some of its paths.

The second part orders the paths. A large crooked transaction contains a
long monotone row of either type, with unused columns in both gaps.
-/

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph Disc Column Depth Depth.Surface Round Flat Steiner Bend

universe u
variable {V : Type u} [Fintype V] {E : SimpleGraph V} {M : List V} {T Z : Set V}
  {n d b c : ℕ}

namespace Active
variable (a : Active E T Z M n d) {D : Column.Rotation a.P}
  {t : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel (b+1)).rim}
  {h : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel c).rim}

/-- A column starting at row b+1 lies on the disk side of that row. -/
theorem arm_core (u : a.Cuts D) (w : Oriented a.U (b+1) t) (bc : b+1 < c) (cd : c ≤ d)
    (i : Fin n) : a.U.privatePath (b+1) c i ⊆ t.core := by
  rintro x (rfl | m)
  · exact w.behind u.nest (Nat.succ_pos b) bc.le cd (a.U.stop_rim (by omega) cd i)
  exact w.after_core u.nest (Nat.succ_pos b) cd i m

/-- Continue all paths of a transaction along columns. -/
theorem later (u : a.Cuts D) (w : Oriented a.U (b+1) t) (o : Oriented a.U c h)
    (bc : b+1 < c) (cd : c ≤ d) {N : Family n} {B : Chord n → Set V} (hm : Matching N)
    (p : Ear.Routes (internal E T) (t.gated (a.U.stop b)) (a.U.stop b) N B) :
    Ear.Routes (internal E T) (a.region h) (a.U.stop (c-1)) N
      (extended (a.U.privatePath (b+1) c) id B) := by
  have early : t.gated (a.U.stop b) ⊆ h.coreᶜ := o.early u.nest w (Nat.succ_pos b) bc cd
  have one : 1 ≤ c := by omega
  have eq : relabel id N = N := by
    ext q
    rw [mem_relabel]
    simp
  rw [← eq]
  refine extend Function.injective_id hm (fun q m => ?_) (fun q m => (p.route q m).conn)
    p.disjoint (fun q m i g => ?_) (fun j => a.arm_region o cd (b+1) j)
    (fun j => a.arm_conn bc cd j) (fun i j ne => private_apart a.U one cd ne)
    (fun i j => private_gate a.U one cd) (fun q m j k => ?_) (fun q m j k => ?_)
  · exact ((p.route q m).sub.trans early).trans Set.subset_union_left
  · exact early ((p.route q m).sub g) (a.gate_core h one cd i)
  · exact ⟨_,((p.route q m).ends j).mpr k,private_first a.U (Nat.succ_pos b) bc cd j⟩
  -- A path meets the columns only in its own gates.
  apply Set.disjoint_left.mpr
  intro x hx arm
  rcases (p.route q m).sub hx with out | ⟨i,rfl⟩
  · exact out (a.arm_core u w bc cd j arm)
  have ne : i ≠ j := fun eq => k (eq ▸ ((p.route q m).ends i).mp hx)
  exact Set.disjoint_left.mp (private_apart a.U (b := b+1) (c := b+1) one cd ne)
    (private_first a.U (Nat.succ_pos b) bc cd i) arm

end Active

/-- A monotone row whose length and spare columns depend on its type. -/
theorem _root_.GNRS.Bend.Crooked.long_row {N : Family n} (h : Crooked N)
    (size room : Bool → ℕ) (pos : ∀ r, 1 ≤ size r)
    (large : (size false+2*room false-1)*(size true+2*room true-1) < N.card) :
    ∃ (rev : Bool) (o : Fin n) (A : Bend.Row N o (size rev)),
      Channel.Sorted o A.y rev ∧ A.Room (room rev) := by
  obtain ⟨o,t,cuts⟩ := h.transaction
  have p := pos false
  have q := pos true
  rcases cuts.es h.toMatching (by omega) (by omega) large with ⟨A,up,_⟩ | ⟨A,down,_⟩
  · exact ⟨false,o,A.reserve le_rfl,A.reserve_up le_rfl up,A.reserve_room le_rfl⟩
  exact ⟨true,o,A.reserve le_rfl,A.reserve_down le_rfl down,A.reserve_room le_rfl⟩

#print axioms Active.arm_core
#print axioms Active.later
#print axioms GNRS.Bend.Crooked.long_row

end GNRS.Tiles
