import Proofs.Combinatorics.GNRSColumnChartSecondaryLaw
import Proofs.Combinatorics.GNRSColumnSeparationAdmission
import Proofs.Combinatorics.GNRSColumnSeparationTransfer

/-!
# Success of the actual main and secondary offers

These bounds hold for every realization of the finite interpolation
table, including ties and both ends of each offset grid. A proposal
arising at one admitted group cannot reach the other endpoint of the
pair. See `main-packing.tex` and `secondary.tex` of the pinned proof.
-/

noncomputable section
namespace GNRS.Column.Root.Contour.Region
open SimpleGraph Interpolation Separation Competition

variable {V I W : Type*} [Fintype V] {G : SimpleGraph V} {l : V → V → ℝ} {o : V}
  {R : Root G l o} {D : R.Contour} {J K : Set ℝ} {S : Region D J} {T : Region D K}
  {r κ low q : ℝ} {m : ℕ} {i : R.Index} {x y : S.Point}

/-- The plateau of the actual shield, independently of height noise. -/
def Plateau (r κ low t : ℝ) : Prop :=
  low + κ*10^6*r/10 ≤ t ∧ t ≤ low + κ*10^6*r - κ*10^6*r/10

/-- A width-δ cell stays inside the unrestricted ball of radius 10δ
around any member. -/
theorem cell.small (wide : S.Wide) (closed : IsClosed J)
    {δ : ℝ} (thin : 1000*S.a ≤ δ) (hi : S.Here i)
    (hx : x.col ∈ S.cell q δ i) (hy : y.col ∈ S.cell q δ i) :
    D.links.metric (point x) (point y) < 10*δ := by
  have p := wide.shortest closed x y (cell.here hi hx) (cell.here hi hy)
  exact lt_of_le_of_lt (D.links.metric_le p.route) (cell.diameter thin hi hx hy)

/-- A designated main cell cannot also contain the partner column. -/
theorem cell.elsewhere (wide : S.Wide) (closed : IsClosed J)
    (hr : 0 < r) (thin : 1000*S.a ≤ r/1000) (hi : S.Here i)
    (hx : x.col ∈ S.cell q (r/1000) i)
    (far : r ≤ D.links.metric (point x) (point y)) : y.col ∉ S.cell q (r/1000) i := by
  intro hy
  linarith only [hr,far,cell.small wide closed thin hi hx hy]

namespace MainClip
variable (M : MainClip S r) (hm : 0 < m) (slots : Slots M.A I W m)

/-- The true raw proposal clears the old field unless a descending
path already exists. -/
theorem raises (wide : S.Wide) (closed : IsClosed J)
    (hr : 0 < r) (hk : 0 < κ) (thin : 1000*S.a ≤ r/1000)
    (here : S.Here x.col) (shape : M.C = S.cell q (r/1000) x.col)
    (pad : S.padded q (r/1000) (r/1000/50) x.col) (flat : Plateau r κ low x.ht)
    (no : ¬ Descends r M.s x) (a : Noises I m) :
    M.s x + 2*r/10^27 < (M.offer hm slots κ low a x).1 := by
  have variation := M.variation
  have interp := M.interp
  rw [shape] at variation interp
  have raise := (main_alternative wide closed hr thin here pad variation interp).resolve_left no hm
  rw [M.formula,ramp_top hr hk x.ht flat.1 flat.2]
  have h := raise (a ∘ slots.cone)
    (M.s M.c + 2*r + r/10^27/m * (a slots.height).val)
    (le_add_of_nonneg_right (by positivity))
  exact (lt_max_iff.mp h).resolve_left (by linarith only [hr])

end MainClip

namespace SecondaryClip
variable (M : SecondaryClip S r) (hm : 0 < m) (slots : SecondarySlots M.A I W m)

/-- The three branches of the actual secondary offer all rise at the
admitted seed. The seed itself is a zero-distance witness. -/
theorem raises (hr : 0 < r) (hk : 0 < κ) (flat : Plateau r κ low x.ht)
    (seed : x ∈ M.F.points) (near : M.old x ≤ M.c + 60*r/10^14)
    (support : M.ordinary = true → M.c - 10*r/10^14 ≤ M.L x) (a : Noises I m) :
    M.old x + 4*r/10^10 ≤ (M.offer hm slots κ low a x).1 := by
  have upper := (abs_le.mp (M.interp.error hm (a ∘ slots.cone) x (M.F.here x seed))).2
  rw [M.F.at_seed seed] at upper
  rw [M.formula]
  dsimp only
  rw [ramp_top hr hk x.ht flat.1 flat.2]
  refine le_min ?_ ?_
  · linarith only [hr,near,(grid_range hm (by positivity : 0 ≤ r/10^11) (a slots.height)).1]
  have shallow : M.old x + 4*r/10^10 ≤ M.c + 5*r/10^10 - Q M.A hm (a ∘ slots.cone) x :=
    by linarith only [upper,near,hr]
  split
  · rename_i ordinary
    exact le_min shallow (by linarith only [hr,support ordinary,near,
      (grid_range hm (by positivity : 0 ≤ r/10^11) (a slots.ordered)).1])
  exact shallow

/-- A proposal from this group cannot act on the other endpoint. An
attaining narrow-band travel to the nearest admitted seed would give
an unrestricted shortcut through the group. -/
theorem elsewhere (wide : S.Wide) (closed : IsClosed J) (hr : 0 < r)
    (hy : S.Here y.col) (far : r ≤ D.links.metric (point x) (point y))
    (close : ∀ w ∈ M.F.points, D.links.metric (point x) (point w) ≤ 10*r/10^14) :
    ¬ M.domain y := by
  intro dom
  let v := M.F.closest y
  have hv : v ∈ M.F.points := M.F.member y
  have p := wide.shortest closed y v hy (M.F.here _ hv)
  have near : D.links.metric (point v) (point y) ≤ r/10^8 :=
    (D.links.metric_le p.back.route).trans dom
  linarith only [hr,far,near,close v hv,D.links.metric_triangle (point x) (point v) (point y)]

end SecondaryClip

#print axioms cell.small
#print axioms cell.elsewhere
#print axioms MainClip.raises
#print axioms SecondaryClip.raises
#print axioms SecondaryClip.elsewhere

end GNRS.Column.Root.Contour.Region
