import Proofs.Combinatorics.GNRSChannelRingSparse

/-!
# Reading a restricted arch in the original graph

The canonical graph change affects none of the traversed lists.
Every rail therefore retains both its original column tracks and
the exact run of original wheel blocks between those tracks.
-/

namespace GNRS.Flat.Channel
open SimpleGraph Set Disc List

variable {V : Type*} {G : SimpleGraph V} {n D a b r : ℕ}
  {U : Channel G n D} {o i j : Fin n} {P : List V}

theorem thin_track (U : Channel G n D) (pa : 1 ≤ a) (bd : b ≤ D) :
    U.thin.track a b = U.track a b := by
  simpa [thin] using U.available_sparse.channel_track pa bd

theorem thin_run (U : Channel G n D) (rd : r ≤ D) :
    (U.thin.wheel r).run = (U.wheel r).run := by
  funext u l k
  rw [Wheel.run,Wheel.run,U.thin_block rd]

theorem thin_start (U : Channel G n D) (r : ℕ) : U.thin.start r = U.start r := by
  change U.start (0+r) = _
  rw [zero_add]

theorem thin_mid (U : Channel G n D) (r : ℕ) : U.thin.mid r = U.mid r := by
  change U.mid (0+r) = _
  rw [zero_add]

theorem Arch.original (h : U.thin.Arch o a r i j P) (pa : 1 ≤ a) (rd : a+r ≤ D) :
    U.Arch o a r i j P := by
  have p := h.line
  rw [U.thin_pin] at p
  obtain ⟨Q,t,u,v⟩ := h.shape
  rw [U.thin_track pa rd] at t
  rw [U.thin_run rd] at u v
  exact ⟨⟨p.first,p.last,p.chain.imp (fun _ _ e => e.1),p.nd⟩,Q,t,u,v⟩

#print axioms thin_track
#print axioms thin_run
#print axioms thin_start
#print axioms thin_mid
#print axioms Arch.original

end GNRS.Flat.Channel
