import Proofs.Combinatorics.GNRSChannelRingLadderTurns
import Proofs.Combinatorics.GNRSChannelRingIndices
import Proofs.Combinatorics.GNRSChannelAnnulusAssign

/-!
# Reading the exposed ladders at the selected old columns

The original assignment of the pins to the wheel blocks is enough
to identify every endpoint. The bars of a ladder may be chosen
in either direction. No assumption is needed that the two banks
belong to the same old channel.
-/

namespace GNRS.Flat.Channel.Fan.Selection
open SimpleGraph Set Tiles
open GNRS.Strip (Corners)

variable {V : Type*} {G P H : SimpleGraph V} {S : Set V} {c : Corners V}
  {n n' D D' a b w l m z r d : ℕ} {U : Channel G n D} {T : Channel P n' D'}
  {f : Fin w → Fin n} {g : Fin w → Fin n'} {rev rev' : Bool}
  {pin : Bool → ℕ → V} {bar : ℕ → Set V} {block block' : ℕ → List V}

theorem choose (bound : r < w) (room : l+2*d+7 ≤ r) :
    Selection w l (l+d+2) (r-d-2) r d := by
  constructor <;> omega

variable (s : Selection w l m z r d)

theorem pin_at {p : ℕ → V} (h : U.Assigned a f rev p block) {i} (ir : i ≤ r) :
    p i = U.stop (a-1) (f (s.slot i)) := by
  have e := h.eq (s.slot i)
  rw [s.value ir] at e
  exact e

theorem pin_early {p : ℕ → V} (h : U.Assigned a f rev p block) :
    ∀ i ≤ d, (p ∘ up l) i = (U.stop (a-1) ∘ (s.early f).rail) i := by
  intro i t
  exact s.pin_at h ((s.up_mem i t).2.trans (s.mz.trans s.zr)).le

theorem pin_late {p : ℕ → V} (h : U.Assigned a f rev p block) :
    ∀ i ≤ d, (p ∘ down r) i = (U.stop (a-1) ∘ (s.late f).rail) i := by
  intro i t
  exact s.pin_at h (s.down_mem i t).2.le

variable [Finite V] (p : U.Assigned a f rev (pin true) block)
  (q : T.Assigned b g rev' (pin false) block')

include p q

theorem left_in (h : Ladder H S c l m pin bar) :
    ∃ R : Traversal H S c.a c.N.reverse c.r c.O.reverse c.c c.W.reverse c.b c.U.reverse d
      (U.stop (a-1) ∘ (s.early f).rail) (T.stop (b-1) ∘ (s.early g).rail), R.Tight := by
  obtain ⟨P,t⟩ := h.left_in (up l) s.up_mem up_inj
  obtain ⟨R,z,_⟩ := P.endpoints (s.pin_early p) (s.pin_early q)
  exact ⟨R,z t⟩

theorem left_out (h : Ladder H S c l m pin bar) :
    ∃ R : Traversal H S c.r c.N c.a c.U c.b c.W c.c c.O d
      (T.stop (b-1) ∘ (s.early g).rail) (U.stop (a-1) ∘ (s.early f).rail), R.Tight := by
  obtain ⟨P,t⟩ := h.left_out (up l) s.up_mem up_inj
  obtain ⟨R,z,_⟩ := P.endpoints (s.pin_early q) (s.pin_early p)
  exact ⟨R,z t⟩

theorem right_in (h : Ladder H S c z r pin bar) :
    ∃ R : Traversal H S c.c c.W.reverse c.b c.U.reverse c.a c.N.reverse c.r c.O.reverse d
      (T.stop (b-1) ∘ (s.late g).rail) (U.stop (a-1) ∘ (s.late f).rail), R.Tight := by
  obtain ⟨P,t⟩ := h.right_in (down r) s.down_mem s.down_inj
  obtain ⟨R,z,_⟩ := P.endpoints (s.pin_late q) (s.pin_late p)
  exact ⟨R,z t⟩

theorem right_out (h : Ladder H S c z r pin bar) :
    ∃ R : Traversal H S c.b c.W c.c c.O c.r c.N c.a c.U d
      (U.stop (a-1) ∘ (s.late f).rail) (T.stop (b-1) ∘ (s.late g).rail), R.Tight := by
  obtain ⟨P,t⟩ := h.right_out (down r) s.down_mem s.down_inj
  obtain ⟨R,z,_⟩ := P.endpoints (s.pin_late p) (s.pin_late q)
  exact ⟨R,z t⟩

#print axioms choose
#print axioms pin_at
#print axioms pin_early
#print axioms pin_late
#print axioms left_in
#print axioms left_out
#print axioms right_in
#print axioms right_out
end GNRS.Flat.Channel.Fan.Selection
