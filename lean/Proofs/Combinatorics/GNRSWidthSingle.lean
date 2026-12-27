import Proofs.Combinatorics.GNRSWidthProtected

/-!
# Testing a reservation at any station before retirement

The tested point may be represented by a different point at
retirement. Their two levels differ by at most twice the travel
distance. The uniform-offset estimate pays half that loss, and
can already involve an independently glued comparison column.
-/

noncomputable section
open scoped Classical
namespace GNRS.Width
open Assembly Finset Relation

variable {V : Type*} [PseudoMetricSpace V] {A B : Set V} {π : V → V}
  {H R : V → ℝ} {k m r : ℕ} {M β γ : ℝ} {C : Setup k m r M β γ}
variable {T : Room H} {Z : Deck C T} {S : Station dist H R A B π k m M β}
variable [Fintype V] {K : Type} {i j : K} {x y : V} {z : Option V} {s : ℝ}

namespace Plot
variable {P Q W : Plot K C T}

variable {locked : Finset K} {F : Trial (V → ℝ)}


namespace Offer
variable (O : P.Offer i locked F) (Z : Deck C T) (f : K → C.Index) (u : F.Ω)

variable {p : ℝ}

theorem level : (O.child Z f u).level (O.names Z f i) =
    shifted (O.select Z f).base C.a (F.val u) := by
  rw [O.here]
  exact (O.select Z f).plus_level (O.free u)

/-- Transport a margin to a proxy, including a possibly negative
remainder. -/
theorem move (lip : |H y - H x| ≤ dist y x)
    (hit : Pass (O.select Z f).base C.a B y s (F.val u)) :
    Clear ((O.child Z f u).level (O.names Z f i)) B
      ((O.child Z f u).level (O.names Z f i) x) (s - 2 * dist y x) := by
  rw [O.level]
  let w := shifted (O.select Z f).base C.a (F.val u)
  have step : |w y - w x| ≤ 2 * dist y x :=
    (O.select Z f).prepared.true_lip C.amp (O.free u) lip
  intro v hv
  have gap : s ≤ |w y - w v| := hit v hv
  exact sub_le_iff_le_add.mpr (by
    linarith only [abs_sub_le (w y) (w x) (w v),gap,step])

theorem single_at (h : P.Need i B x z) (lip : |H y - H x| ≤ dist y x)
    (small : s ≤ T.size)
    (hit : Pass (O.select Z f).base C.a B y s (F.val u)) :
    Estimate (O.lifted Z f u).trial x z (s/2 - dist y x) := by
  have size : s - 2 * dist y x ≤ T.size := sub_le_self _ (by positivity) |>.trans small
  have old := h.2 (O.child Z f u) (O.names Z f) _ size (O.move Z f u lip hit)
  rw [show (s - 2 * dist y x)/2 = s/2 - dist y x by ring] at old
  apply Estimate.lift _ (O.legal Z f u).compare_all
  exact old.bind (fresh_conserves _ _ _)

/-- The probability bound refers only to the current launch. All
later preparations and random assignments have already been handled
uniformly under each realization. -/
theorem single (h : P.Need i B x z) (lip : |H y - H x| ≤ dist y x)
    (pos : 0 < s) (small : s ≤ T.size)
    (test : ∀ h0, Prepared dist H h0 C.a → p ≤ F.chance (Pass h0 C.a B y s)) :
    O.launch.Earn x z (p * (s/2) - dist y x) := by
  refine ⟨h.1, fun Z f => Estimate.success (O.restored Z f)
    (test _ (O.select Z f).prepared) (by positivity) dist_nonneg ?_⟩
  exact fun u hit => O.single_at Z f u h lip small hit

#print axioms level
#print axioms move
#print axioms single_at
#print axioms single

end Offer
end Plot
end GNRS.Width
