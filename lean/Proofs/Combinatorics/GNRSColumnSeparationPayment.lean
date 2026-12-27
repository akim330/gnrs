import Proofs.Combinatorics.GNRSColumnSeparationOffers

/-!
# From successful proposals to payment in either order

A strict lower bound on one offer remains valid after selection of the
winning offer. The orientation and offset of the old identifier cancel
in the absolute displacement. A displacement twice the idle cutoff at
one endpoint is enough if the other endpoint stays unchanged.
-/

noncomputable section
set_option maxRecDepth 4000

namespace GNRS.Column.Root.Contour
open SimpleGraph Problem Links.Schedule Competition Interpolation Separation

variable {V N W : Type*} [Fintype V] {G : SimpleGraph V} {l : V → V → ℝ} {o : V}
  {R : Root G l o} {D : R.Contour} {F : R.Duo} {r low q : ℝ} {x y : V}
  {P : R.Signal} {s : Fin 2} {m : ℕ} {I : Set ℝ} {S : D.Region I}

/-- Ordinary charts accept every seed. For ordered charts the reference
value c here is the raw comparison value before the orientation σ. -/
def Model.Accepts (M : Model D) (c r : ℝ) (w : S.Point) (σ : Bool) : Prop :=
  M.base.isOrdered = false ∨ Region.admits M.raw c r w σ

namespace Eligible
variable (E : D.Eligible F r x y)
include E

/-- A successful signal in a single system pays both orientations. -/
theorem paid (gap : (1/10^160)*r ≤ |P s (point R x) - P s (point R y)|) :
    D.links.Pays r (1/10^160) F P x y ∧ D.links.Pays r (1/10^160) F P y x :=
  ⟨.gap s (E.same s) (.inr gap),
    .gap s (E.same s).symm (.inr (by rw [abs_sub_comm]; exact gap))⟩

/-- A change at one endpoint overwhelms the idle gap. -/
lemma moves (moved : 2*(1/10^160)*r ≤ |P s (point R x) - (F s).field (point R x)|)
    (stay : P s (point R y) = (F s).field (point R y)) :
    D.links.Pays r (1/10^160) F P x y ∧ D.links.Pays r (1/10^160) F P y x := by
  refine E.paid (s := s) ?_
  rw [stay]
  have t := abs_sub_le (P s (point R x)) ((F s).field (point R y)) ((F s).field (point R x))
  rw [abs_sub_comm ((F s).field (point R y))] at t
  linarith only [t,moved,(E.small s).2]

/-- Main success when the descender test fails in the active broad
component. The offer can be replaced by a larger winner. -/
theorem main_pays (M : S.MainClip r) (hm : 0 < m) (slots : Region.Slots M.A N W m)
    (hx : (point R x).2 ∈ I) (wide : S.Wide) (closed : IsClosed I)
    (thin : 1000*S.a ≤ r/1000) (here : S.Here (.inl x))
    (shape : M.C = S.cell q (r/1000) (.inl x))
    (pad : S.padded q (r/1000) (r/1000/50) (.inl x))
    (flat : Region.Plateau r (1/10^70) low (point R x).2)
    (no : ¬ Region.Descends r M.s (vertex S x hx))
    (a : Noises N m) {new : ℝ}
    (wins : (M.offer hm slots (1/10^70) low a (vertex S x hx)).1 ≤ new)
    (change : |P 0 (point R x) - (F 0).field (point R x)| =
      (1/10^70)*|new - M.s (vertex S x hx)|)
    (stay : P 0 (point R y) = (F 0).field (point R y)) :
    D.links.Pays r (1/10^160) F P x y ∧ D.links.Pays r (1/10^160) F P y x := by
  refine E.moves ?_ stay
  rw [change]
  have raise := M.raises hm slots (x := vertex S x hx) (κ := 1/10^70) wide closed E.pos
    (by norm_num) thin here shape pad flat no a
  linarith only [E.pos,raise,wins,le_abs_self (new - M.s (vertex S x hx))]

/-- A selected narrow group pays as soon as one of its admitted seeds
is our endpoint and the partner stays unchanged. -/
theorem secondary_pays (M : S.SecondaryClip r) (hm : 0 < m)
    (slots : Region.SecondarySlots M.A N W m) (hx : (point R x).2 ∈ I)
    (flat : Region.Plateau r (1/10^106) low (point R x).2)
    (seed : vertex S x hx ∈ M.F.points)
    (near : M.old (vertex S x hx) ≤ M.c + 60*r/10^14)
    (support : M.ordinary = true → M.c - 10*r/10^14 ≤ M.L (vertex S x hx))
    (a : Noises N m) {new : ℝ}
    (wins : (M.offer hm slots (1/10^106) low a (vertex S x hx)).1 ≤ new)
    (change : |P 1 (point R x) - (F 1).field (point R x)| =
      (1/10^106)*|new - M.old (vertex S x hx)|)
    (stay : P 1 (point R y) = (F 1).field (point R y)) :
    D.links.Pays r (1/10^160) F P x y ∧ D.links.Pays r (1/10^160) F P y x := by
  refine E.moves ?_ stay
  rw [change]
  have raise := M.raises hm slots (κ := 1/10^106) E.pos (by norm_num) flat seed near support a
  linarith only [E.pos,raise,wins,le_abs_self (new - M.old (vertex S x hx))]

end Eligible

#print axioms Eligible.paid
#print axioms Eligible.moves
#print axioms Eligible.main_pays
#print axioms Eligible.secondary_pays

end GNRS.Column.Root.Contour
