module

public import Proofs.Combinatorics.GNRSColumnSeparationRun
public import Proofs.Combinatorics.GNRSColumnChartMainEdit
public import Proofs.Combinatorics.GNRSColumnTileLaw

/-!
# Gluing the entire main run

Each awarded point lies in the open interior of a processed height
interval. The location of a successful proposal is therefore canonical.
For a metric ball avoiding the height boundaries the same site works for
all representatives, so the component estimate transfers unchanged.
-/

@[expose] public section

noncomputable section
open scoped Classical
set_option maxRecDepth 4000
namespace GNRS.Column.Root.Contour.MainRun
open SimpleGraph Problem Separation Links.Schedule

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {l : V → V → ℝ} {o : V}
  {R : Root G l o} {D : R.Contour} {F : R.Duo} {r M : ℝ} {x : V}
  {n : ℕ} {j : Fin (n+1)} {c : Set R.Index → Bool}
  {A : D.Valid (1/10^70) r false (F 0)} {T : Tiles D M (r/10^64) n}
  (H : MainRun A T j c)

/-- The main-plane award at a fixed realization is legal simultaneously
over all component labels and for any lower validation scale. -/
theorem joint (draw : ∀ z, Noises (H.I z) n) (s : ℝ) :
    Joint A s true T.loc (fun z => H.award z (draw z)) := by
  have hk : 0 < (1:ℝ)/10^70 := by norm_num
  refine ⟨?_,fun z _ _ h => (H.batch z).allowed hk (draw z) h,
    fun z _ _ h => (H.batch z).inside hk (draw z) h,
    fun z x => (H.batch z).sign hk (draw z) true x,
    fun z => (H.batch z).edit hk (draw z) H.pos (by norm_num)⟩
  intro z x i h
  obtain ⟨here,interior⟩ := (H.batch z).support hk (draw z) H.pos h
  rw [show (1:ℝ)/10^70*10^6*r = r/10^64 by ring] at interior
  exact T.loc_of_interior z interior here

/-- A height window in the old identifier suffices, even for a point
directly at a radial or interpolation boundary. -/
theorem stability {t : ℝ} (ht : 0 ≤ t) (rad : t ≤ r/10^58)
    (avoid : ¬ Boundary (Tiling.step (r/10^64) n) (point R x).2 t T.shift)
    (same : (F 0).common D.links.metric (point R x) t) :
    (T.tables H.I).prob (fun a =>
      ¬ ((T.collect H.award a).new A).common D.links.metric (point R x) t) ≤
      ((1 : ℝ) * (6*(Region.generations (1/10^26)+1)+1 : ℕ) + 1)^2 *
        (4*(t/(1/10^70)) + r/n) / (r/10^56) :=
  T.persistence A H.award avoid same (fun z => H.persistence z _ ht rad same)

end GNRS.Column.Root.Contour.MainRun
