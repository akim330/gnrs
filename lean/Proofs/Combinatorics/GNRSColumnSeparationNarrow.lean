import Proofs.Combinatorics.GNRSColumnSeparationMovement
import Proofs.Combinatorics.GNRSColumnChartSecondaryBatch
import Proofs.Combinatorics.GNRSColumnGeometryClips

/-!
# Successful secondary updates at the admitted endpoint

The support and height estimates apply to the raw clipped offer.
Selection in the actual simultaneous batch can only improve it. At
the partner, suppression of all incident proposals keeps the original
threshold regardless of offers elsewhere in its own component.
-/

noncomputable section
open scoped Classical
set_option maxRecDepth 4000
namespace GNRS.Column.Root.Contour
open SimpleGraph Problem Separation Links.Schedule

variable {V N L : Type*} [Fintype V] [Fintype L] {G : SimpleGraph V} {l : V → V → ℝ}
  {o : V} {R : Root G l o} {D : R.Contour} {F : R.Duo} {r u v : ℝ} {x y : V}
  {I J : Set ℝ} {S : D.Region J} {T : D.Region I} {n m : ℕ} {j : Fin (n+1)}
  {A : D.Valid (1/10^70) r false (F 0)} {B : D.Valid (1/10^106) r true (F 1)}
  {H : Secondary A B T J u v j} {σ : Bool}

namespace Region.SecondaryBatch
variable (M : SecondaryBatch B S L N m v) (a : Noises N m)

/-- Any winner at the seed has at least the prescribed raw gain, even
if the cell's own proposal is displaced by another. -/
theorem moved (hr : 0 < r) (b : L) (w : S.Point) (here : S.Here w.col)
    (flat : Plateau r (1/10^106) v w.ht)
    (seed : w ∈ (M.clip b).F.points)
    (near : (M.clip b).old w ≤ (M.clip b).c + 60*r/10^14)
    (support : (M.clip b).ordinary = true → (M.clip b).c - 10*r/10^14 ≤ (M.clip b).L w) :
    2*(1/10^160)*r ≤
      |(M.award (by norm_num) a).signal (F 1) (1/10^106) (point w) - (F 1).field (point w)| := by
  have hk : 0 < (1:ℝ)/10^106 := by norm_num
  have dom : (M.clip b).domain w := by
    unfold SecondaryClip.domain
    rw [Seeds.at_seed _ seed]
    positivity
  have gain := (M.clip b).raises M.hm (M.draw b) hr hk flat seed near support a
  rw [M.agrees b w here dom] at gain
  refine le_trans ?_ ((M.round hk a).lower hk b w here dom)
  change _ ≤ (1/10^106)*(((M.clip b).offer M.hm (M.draw b) (1/10^106) v a w).1 -
    B.old M.σ (w.col,w.ht))
  linarith only [gain,hr]

/-- No active incident group means the threshold at the partner cannot
change. Dependencies on the other components are immaterial. -/
theorem untouched (hy : (Links.Schedule.point R y).2 ∈ J)
    (off : ∀ b, ¬ (M.clip b).domain (vertex S y hy)) :
    (M.award (by norm_num) a).signal (F 1) (1/10^106) (Links.Schedule.point R y) =
      (F 1).field (Links.Schedule.point R y) := by
  apply Round.untouched
  exact fun b _ _ => off b

end Region.SecondaryBatch

/-- Use the actual membership, support and chosen center of the
admitted group. No extra hypothesis about the chosen field is needed. -/
theorem Secondary.Suitable.moved (h : H.Suitable x) (c : H.Component S)
    (here : S.Here (.inl x))
    (accepted : (oldAt B x).Accepts h.group.raw r (vertex S x h.first) σ)
    (M : Region.SecondaryBatch B S L N m v) (a : Noises N m)
    (b : L) (eq : M.clip b = (h.active here accepted).clip c) :
    2*(1/10^160)*r ≤
      |(M.award (by norm_num) a).signal (F 1) (1/10^106) (point R x) -
        (F 1).field (point R x)| := by
  have data := h.raised_data c here accepted
  apply M.moved a H.pos b (vertex S x h.first) here h.narrow
  · rw [eq]; exact data.1
  · rw [eq]; exact data.2.1
  · rw [eq]; exact data.2.2

#print axioms Region.SecondaryBatch.moved
#print axioms Region.SecondaryBatch.untouched
#print axioms Secondary.Suitable.moved

end GNRS.Column.Root.Contour
