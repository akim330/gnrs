import Proofs.Combinatorics.GNRSClosingCrossTrace
import Proofs.Combinatorics.GNRSStripRooted
import Proofs.Combinatorics.GNRSGrowState

/-!
# A cross at the bare rim gives a cross on the gates

A cross of a protected cell at its bare rim yields a cross inside row 8,
which is then rerouted through six rows and ends on the gates of row 7.
Hence such a cell with at least s+7 rows is not free of crosses.
-/

noncomputable section
open scoped Classical
namespace GNRS.Flat.Oriented
open SimpleGraph Disc Set Round Depth

variable {V : Type*} [Fintype V] {G P : SimpleGraph V} {K S Z R : Set V} {n d a b : ℕ}
  {D₀ : Column.Rotation P} {U : Channel P n d} {h : Halo G Z K R D₀ (U.wheel b).rim}
  {l : Halo G Z K R D₀ (U.wheel a).rim}

/-- For a single cross, six rows before the gates are enough. -/
theorem rooted_cross (o : Oriented U b h) (u : Nest G Z K R D₀ U) (v : Oriented U a l)
    (ha : 6 < a) (ab : a < b) (bd : b ≤ d) (hn : 6 ≤ n)
    (bad : ¬ Clear h.rest S (U.wheel b).rim) :
    Ear.Crooked h.rest (l.coreᶜ ∪ Set.range (U.stop (a-1))) (U.stop (a-1)) 2 := by
  obtain ⟨g,w⟩ := o.screen u v (by omega) ab bd ha hn
  have : NeZero n := ⟨by omega⟩
  exact Strip.root_cross ⟨h.band g.sub (fun _ _ => g.off),g.gates,
    Strip.one_band w.layers w.shield⟩ bad

#print axioms rooted_cross
end GNRS.Flat.Oriented

namespace GNRS.Tiles
open SimpleGraph Disc Column Depth Depth.Surface Round Flat Steiner Bend

universe u
variable {V : Type u} [Fintype V] {E : SimpleGraph V} {M : List V} {T Z : Set V} {n d s : ℕ}

/-- A cell with a cross at its bare rim has a cross at a usable row. -/
theorem Active.crossed (a : Active E T Z M n d) (hn : 6 ≤ n) (hd : 9 ≤ d) (hs : s+7 ≤ d)
    (live : ∀ x y, (internal E T).Adj x y → x ∉ Z)
    (bad : ¬ Clear (internal E T) T M) : ¬ a.Free s (Nested · 1) := by
  obtain ⟨D,b⟩ := a.cuts
  obtain ⟨l,v⟩ := b.nest.orient 7 (by omega) (by omega)
  obtain ⟨h,o⟩ := b.nest.orient 8 (by omega) (by omega)
  obtain ⟨F,B,crooked,card,routes⟩ := o.rooted_cross b.nest v (by omega) (by omega) (by omega) hn
    fun flat => bad (a.no_cross b h (by omega) (by omega) live flat)
  intro free
  refine free 7 (by omega) (by omega) ⟨D,b,l,v,F,B,crooked.toMatching,
    crooked.nested_one (Finset.card_pos.mp (by omega)),fun p hp => ?_,routes.disjoint⟩
  have r := routes.route p hp
  exact ⟨r.sub,r.conn.mono fun _ _ (e : h.rest.Adj _ _) => e.1.1,r.ends⟩

#print axioms Active.crossed
end GNRS.Tiles
