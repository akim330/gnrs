import Proofs.Combinatorics.GNRSStripNest
import Proofs.Combinatorics.GNRSCylinderEnvelope

/-!
# The shifted channel in the search graph

The actual part of a channel between the two cuts suffices for
the planar collar. Its edges may live in an arbitrary graph which
on society vertices uses only edges of the remainder.
-/

noncomputable section
namespace GNRS.Flat
open SimpleGraph Disc Set Strip

variable {V : Type*} [Fintype V] {G H P : SimpleGraph V}
  {Z K R S : Set V} {D₀ : Column.Rotation P}
  {n d u q a c : ℕ} {U : Channel P n d}
  {l : Halo G Z K R D₀ (U.wheel (u+c)).rim}
  {L : List V}

namespace Oriented

variable (v : Oriented U (u+c) l)
include v

lemma band_society (depth : u+c ≤ d) (le : a ≤ c) :
    U.band (u+a) (c-a) ⊆ l.society := by
  rintro x (⟨r,lo,hi,m⟩|⟨r,lo,hi,j,m⟩)
  · rcases lt_or_eq_of_le (show r ≤ u+c by omega) with lt|rfl
    · exact l.society_iff.mpr (.inl (l.free (v.before r lt) m))
    exact l.in_society m
  exact l.society_iff.mpr (.inl (l.free (v.inward depth (s := r) (by omega) j) m))

lemma shifted_survey (s : Nest G Z K R D₀ U) (b : U.Available H u q)
    (ha : 1 ≤ a) (ac : a+8 ≤ c) (cq : c ≤ q)
    (step : ∀ ⦃x y⦄, x ∈ l.society → y ∈ l.society → H.Adj x y → l.rest.Adj x y) :
    Nonempty (Survey b.channel l.society K a c) := by
  have depth : u+c ≤ d := by have := b.depth; omega
  apply s.survey ha ac cq depth (fun _ h => b.channel_rim (h.trans cq))
    (fun _ _ => rfl) _ step
  rw [b.channel_band (by omega)]
  exact v.band_society depth (by omega)

/-- In particular no unused chord from the disk bank is needed. -/
theorem envelope_survey (s : Nest G Z K R D₀ U) (h : Halo G Z K R D₀ L)
    (b : U.Available (h.envelope l) u q)
    (ha : 1 ≤ a) (ac : a+8 ≤ c) (cq : c ≤ q) :
    Nonempty (Survey b.channel l.society K a c) :=
  v.shifted_survey s b ha ac cq (fun _ _ x y e => l.local_edge h e x y)

#print axioms band_society
#print axioms shifted_survey
#print axioms envelope_survey
end Oriented
end GNRS.Flat
