import Proofs.Combinatorics.GNRSChannelAnnulusArm
import Proofs.Combinatorics.GNRSCylinderAvailable

/-!
# Preserving selected column lists in a restricted channel

Parts of a radial path may be used in several different host
graphs. Although the graph and numbering change, the two gates
and the block alone determine the traversal of a wheel.
-/

namespace GNRS.Flat.Channel.Available
open SimpleGraph Set Disc List

variable {V : Type*} {G H : SimpleGraph V} {n d a b r u q : ℕ}
  {U : Channel G n d} (v : U.Available H u q)

theorem channel_run (hr : 1 ≤ r) (rq : r ≤ q) :
    v.channel.run r = U.run (u+r) := by
  funext i
  rw [run,run,v.channel_block rq,v.channel_stop hr]
  rfl

theorem channel_track (ha : 1 ≤ a) (bq : b ≤ q) :
    v.channel.track a b = U.track (u+a) (u+b) := by
  funext i
  rw [track,track,Nat.add_sub_add_left,← List.map_add_range',List.flatMap_map]
  apply List.flatMap_congr
  intro t ht
  obtain ⟨s,h,e⟩ := List.mem_range'.mp ht
  rw [one_mul] at e
  rw [v.channel_run (r := t) (by omega) (by omega)]
  rfl

theorem channel_leg (ha : 1 ≤ a) (ab : a ≤ b) (bq : b ≤ q) :
    v.channel.leg a b = U.leg (u+a) (u+b) := by
  funext i
  rw [leg,leg,v.channel_track ha bq,v.channel_stop (hr := by omega)]

theorem channel_stem (rb : r < b) (bq : b ≤ q) :
    v.channel.stem r b = U.stem (u+r) (u+b) := by
  funext i
  rw [stem,stem,v.channel_leg (by omega) rb bq]
  rfl

theorem channel_column (bq : b ≤ q) :
    v.channel.column a b = U.column (u+a) (u+b) := by
  funext i
  ext z
  constructor
  · rintro ⟨t,at',tb,m⟩
    refine ⟨u+t,by omega,by omega,?_⟩
    rw [sectionAt,v.channel_block (by omega)] at m
    exact m
  rintro ⟨t,at',tb,m⟩
  refine ⟨t-u,by omega,by omega,?_⟩
  rw [sectionAt,v.channel_block (by omega)]
  change z ∈ U.sectionAt (u+(t-u)) i
  rwa [show u+(t-u) = t by omega]

theorem channel_privatePath (hb : 1 ≤ b) (bq : b ≤ q) :
    v.channel.privatePath a b = U.privatePath (u+a) (u+b) := by
  funext i
  rw [privatePath,privatePath,v.channel_stop hb,v.channel_column bq]

#print axioms channel_run
#print axioms channel_track
#print axioms channel_leg
#print axioms channel_stem
#print axioms channel_column
#print axioms channel_privatePath

end GNRS.Flat.Channel.Available
