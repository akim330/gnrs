import Proofs.Combinatorics.GNRSStripFinal
import Proofs.Combinatorics.GNRSStripEnvelope

/-!
# Whole protected disks in the original unshifted channel

Specialize the open sides to oriented nested circuits. This
identifies the disk avoided by the deletion, including vertices
not on the sampled cycles or radial paths of the channel.
-/

noncomputable section
namespace GNRS.Flat
open SimpleGraph Disc Set Strip

variable {V : Type*} [Fintype V] {G H P : SimpleGraph V}
  {Z K R S : Set V} {D₀ : Column.Rotation P}
  {n d u q a c t r : ℕ} {U : Channel P n d}
  {l : Halo G Z K R D₀ (U.wheel (u+c)).rim}
  {L : List V}

namespace Oriented

theorem shifted_survey_exact (v : Oriented U (u+c) l)
    (s : Nest G Z K R D₀ U) (b : U.Available H u q)
    (ha : 1 ≤ a) (ac : a+8 ≤ c) (cq : c ≤ q)
    (step : ∀ ⦃x y⦄, x ∈ l.society → y ∈ l.society → H.Adj x y → l.rest.Adj x y) :
    ∃ o : Survey b.channel l.society K a c,
      o.openSide = fun t => Nest.gap G Z K R D₀ U (u+t) := by
  have depth : u+c ≤ d := by have := b.depth; omega
  apply s.survey_exact ha ac cq depth (fun _ h => b.channel_rim (h.trans cq))
    (fun _ _ => rfl) _ step
  rw [b.channel_band (by omega)]
  exact v.band_society depth (by omega)

theorem envelope_survey_exact (v : Oriented U (u+c) l)
    (s : Nest G Z K R D₀ U) (h : Halo G Z K R D₀ L)
    (b : U.Available (h.envelope l) u q)
    (ha : 1 ≤ a) (ac : a+8 ≤ c) (cq : c ≤ q) :
    ∃ o : Survey b.channel l.society K a c,
      o.openSide = fun t => Nest.gap G Z K R D₀ U (u+t) :=
  v.shifted_survey_exact s b ha ac cq (fun _ _ x y e => l.local_edge h e x y)

/-- At the selected row itself one must also use that the
screen is disjoint from the entire defining circuit. -/
theorem protected_core {b : U.Available H u q} {o : Survey b.channel S K a c}
    {p w h k j : ℕ} {M : Belt H S p w h k} {W : Blocks w j} {D : Finset V} {i : Fin j}
    {g : Halo G Z K R D₀ (U.wheel (u+t)).rim} (v : Oriented U (u+t) g)
    (eq : o.openSide = fun t => Nest.gap G Z K R D₀ U (u+t))
    (dry : Dry o M W D i r t) : Disjoint g.core (M.pay W D i : Set V) := by
  apply Set.disjoint_left.mpr
  intro x hx paid
  have clear := dry.free
  rw [b.channel_rim (show t ≤ q by have := dry.space; have := o.size; omega)] at clear
  have off := Set.disjoint_right.mp clear (M.paid W D i paid)
  have safe := dry.safe
  rw [eq] at safe
  exact Set.disjoint_left.mp safe ⟨g,v,hx,off⟩ paid

#print axioms shifted_survey_exact
#print axioms envelope_survey_exact
#print axioms protected_core
end Oriented
end GNRS.Flat
