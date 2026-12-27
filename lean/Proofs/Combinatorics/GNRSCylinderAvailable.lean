import Proofs.Combinatorics.GNRSCylinderInclusion
import Proofs.Combinatorics.GNRSChannelAnnulusShift

/-!
# Moving a channel by its actual edges

It suffices to preserve every step of the wheels and of their
radial paths. Chords between nonconsecutive sites may have
already been assigned to the disk and need not be available.
-/

noncomputable section
open scoped Classical
namespace GNRS.Flat
open SimpleGraph Disc Set Round Depth

variable {V : Type*} {n p d t a : ℕ} {G H P : SimpleGraph V} {D K S C Z R : Set V}
  {f : Fin p → V} {x y z : V} {i j k : Fin n} {r s : ℕ}
  {F : Set (List V)}

/-- Re-use the same ordered wheel in its new graph. -/
def Wheel.restrictTo (W : Wheel P n) (c : Circuit H W.rim) : Wheel H n where
  count := W.count
  start := W.start
  stop := W.stop
  block := W.block
  line i := by
    refine ⟨(W.line i).first,(W.line i).last,?_,(W.line i).nd⟩
    apply List.isChain_iff_forall_rel_of_append_cons_cons.mpr
    intro x y l r eq
    exact c.edge (W.within ⟨l,r,eq⟩)
  join i j step := c.edge (W.seam step)
  apart := W.apart

namespace Channel

variable {U : Channel P n d} {b q : ℕ}

/-- The old graph and the new one may disagree on every unused
edge, including edges within a wheel. -/
structure Available (U : Channel P n d) (H : SimpleGraph V) (a q : ℕ) : Prop where
  depth : a+q ≤ d
  cycle : ∀ r, a ≤ r → r ≤ a+q → Circuit H (U.wheel r).rim
  line : ∀ r, a ≤ r → r < a+q → ∀ i, Line H (U.start r i) (U.stop r i)
    (Depth.segment (U.start r i) (U.mid r i) (U.stop r i))

namespace Available
variable (v : U.Available H a q)

def wheel (r : ℕ) : Wheel H n :=
  (U.wheel (a+min r q)).restrictTo (v.cycle _ (by omega) (by omega))

lemma block (hr : r ≤ q) : (v.wheel r).block = (U.wheel (a+r)).block := by
  change (U.wheel (a+min r q)).block = _
  rw [min_eq_left hr]

lemma rim (hr : r ≤ q) : (v.wheel r).rim = (U.wheel (a+r)).rim := by
  unfold Wheel.rim
  rw [v.block hr]

def channel : Channel H n q where
  wheel := v.wheel
  start r := U.start (a+r)
  stop r := U.stop (a+r)
  mid r := U.mid (a+r)
  apart r hr s hs ne := by
    rw [v.rim hr,v.rim hs]
    have := v.depth
    exact U.apart _ (by omega) _ (by omega) (by omega)
  first r hr i := by
    rw [v.block hr.le]
    exact U.first _ (by have := v.depth; omega) _
  last r hr i := by
    rw [v.block hr]
    exact U.last (a+r) (by have := v.depth; omega) _
  path _ hr := v.line _ (by omega) (by omega)
  clear r hr i s hs := by
    rw [v.rim hs]
    have := v.depth
    exact U.clear _ (by omega) _ _ (by omega)
  disjoint r hr s hs i j ne := by
    have := v.depth
    exact U.disjoint _ (by omega) _ (by omega) _ _ (by omega)

lemma channel_rim (hr : r ≤ q) : (v.channel.wheel r).rim = (U.wheel (a+r)).rim := v.rim hr

lemma channel_block (hr : r ≤ q) : (v.channel.wheel r).block = (U.wheel (a+r)).block :=
  v.block hr

lemma channel_stop (hr : 1 ≤ r) : v.channel.stop (r-1) = U.stop (a+r-1) := by
  change U.stop (a+(r-1)) = _
  rw [show a+(r-1) = a+r-1 by omega]

lemma channel_band (fit : r+b ≤ q) :
    v.channel.band r b = U.band (a+r) b := by
  ext x
  constructor
  · rintro (⟨s,l,t,m⟩|⟨s,l,t,i,m⟩)
    · rw [v.channel_rim (by omega)] at m
      exact .inl ⟨a+s,by omega,by omega,m⟩
    exact .inr ⟨a+s,by omega,by omega,i,m⟩
  rintro (⟨s,l,t,m⟩|⟨s,l,t,i,m⟩)
  · refine .inl ⟨s-a,by omega,by omega,?_⟩
    rwa [v.channel_rim (by omega),show a+(s-a) = s by omega]
  refine .inr ⟨s-a,by omega,by omega,i,?_⟩
  change x ∈ nodes (U.mid (a+(s-a)) i)
  rwa [show a+(s-a) = s by omega]

#print axioms wheel
#print axioms block
#print axioms rim
#print axioms channel
#print axioms channel_rim
#print axioms channel_block
#print axioms channel_stop
#print axioms channel_band

end Available
#print axioms Available
end Channel
#print axioms Wheel.restrictTo
end GNRS.Flat
