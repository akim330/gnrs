import Proofs.Combinatorics.GNRSColumnChartConstants
import Proofs.Combinatorics.GNRSColumnGeometryRun
import Proofs.Combinatorics.GNRSColumnStage
import Proofs.Combinatorics.GNRSColumnTileLaw

/-!
# Conditional law of the secondary table draw

Both height shifts, both radial shifts, the comparison sign and the
group coins are fixed. A different finite table is then sampled for
every narrow component. The local persistence estimate applies at
the unique relevant component, with no union over the number of sites.
-/

noncomputable section
open scoped Classical
set_option maxRecDepth 4000
namespace GNRS.Column.Root.Contour.Stage
open SimpleGraph Separation Links.Schedule

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {l : V → V → ℝ} {o : V}
  {R : Root G l o} {D : R.Contour} {F : R.Duo} {r s M t η : ℝ} {x : V}
  {n : ℕ} (Z : D.Stage F r s M n) (h j : Noises Bool n) (σ : Bool)
    (c : Set R.Index → Bool)

/-- All broad and narrow components use the same old cone cap bound. -/
theorem secondaryRun : SecondaryRun Z.A Z.B (Z.broad h) (Z.narrow h) (j true) σ c :=
  ⟨Z.pos,Z.count,Z.room,Z.caps⟩

/-- The actual simultaneous update, changing only system B. -/
def secondaryDraw : Draw R.Change :=
  let H := Z.secondaryRun h j σ c
  let T := Z.narrow h
  (T.tables H.I).map fun draw => secondaryChange F Z.B (T.collect H.award draw)

theorem secondary_valid : (Z.secondaryDraw h j σ c).Every (D.Advances r s F) := by
  apply Draw.every_map
  exact fun draw => Z.secondary_legal ((Z.secondaryRun h j σ c).joint s draw)

/-- Only the narrow height avoidance is required here. Broad-band
containment and the empty proposal case are resolved before sampling. -/
theorem secondary_stability (ht : 0 < t) (rad : t ≤ r/10^58) (fine : 1/(n : ℝ) ≤ η)
    (avoid : ¬ Boundary (Tiling.step (r/10^100) n) (point R x).2 t (h true))
    (same : D.links.Together F x t) :
    (Z.secondaryDraw h j σ c).prob (fun b => ¬ D.links.Together b.next x t) ≤
      clipK * (t/r + η) := by
  unfold secondaryDraw
  dsimp only
  rw [Draw.prob_map]
  let H := Z.secondaryRun h j σ c
  let T := Z.narrow h
  have bound := T.persistence Z.B H.award avoid (same 1)
    (fun z here window => (H.persistence z _ ht.le rad (same 1) here window).trans
      (secondary_bound Z.pos ht Z.count fine))
  refine le_trans (Draw.prob_mono _ ?_) bound
  intro draw fail ok
  exact fail (secondary_together Z.B _ same ok)

#print axioms secondaryRun
#print axioms secondaryDraw
#print axioms secondary_valid
#print axioms secondary_stability
end GNRS.Column.Root.Contour.Stage
