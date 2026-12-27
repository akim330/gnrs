import Proofs.Combinatorics.GNRSColumnSeparationMainLaw
import Proofs.Combinatorics.GNRSColumnChartConstants

/-!
# The main law with exposed coins and offsets

The common mode sampler chooses one pair of radial offsets and a whole
coin table. This file gives the uniform estimates conditional on all
these choices, including the finite cylinder sufficient for success in
either ordering of the pair.
-/

noncomputable section
open scoped Classical
set_option maxRecDepth 4000
namespace GNRS.Column.Root.Contour.Stage
open SimpleGraph Problem Separation Links.Schedule

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {l : V → V → ℝ} {o : V}
  {R : Root G l o} {D : R.Contour} {F : R.Duo} {r s M t η : ℝ} {x y : V}
  {n : ℕ} (Z : D.Stage F r s M n) (h j : Noises Bool n)

def mainDraw (c : Set R.Index → Bool) : Draw R.Change :=
  Z.mainTables h (j false) c

theorem mainDraw_valid (c : Set R.Index → Bool) :
    (Z.mainDraw h j c).Every (D.Advances r s F) := by
  apply Draw.every_map
  exact fun draw => Z.main_legal ((Z.mainRun h (j false) c).joint draw s)

/-- Conditional on the old ball and the broad height offset. -/
theorem mainDraw_bound (c : Set R.Index → Bool)
    (ht : 0 < t) (rad : t ≤ r/10^58) (fine : 1/(n : ℝ) ≤ η)
    (avoid : ¬ Boundary (Tiling.step (r/10^64) n) (point R x).2 t (h false))
    (same : D.links.Together F x t) :
    (Z.mainDraw h j c).prob (fun b => ¬ D.links.Together b.next x t) ≤
      clipK * (t/r + η) := by
  unfold mainDraw mainTables
  dsimp only
  rw [Draw.prob_map]
  refine le_trans (Draw.prob_mono _ ?_) (((Z.mainRun h (j false) c).stability ht.le rad
    avoid (same 0)).trans (Contour.main_bound Z.pos ht Z.count fine))
  intro a fail ok
  exact fail (main_together Z.A _ same ok)

/-- The failed descent test chooses two distinct coin coordinates,
leaving every noise entry free. -/
theorem mainDraw_success (k : (Z.broad h).Levels) (E : D.Eligible F r x y)
    (hx : (point R x).2 ∈ (Z.broad h).band k) (hy : (point R y).2 ∈ (Z.broad h).band k)
    (pad : let T := Z.broad h
           let S := T.piece (T.slot k (.inl x))
           S.padded (Tiling.low (r/1000) (j false) (S.b (.inl x))) (r/1000) (r/1000/50) (.inl x))
    (flat : Region.Plateau r (1/10^70) ((Z.broad h).low k) (point R x).2)
    (other : Region.Plateau r (1/10^70) ((Z.broad h).low k) (point R y).2)
    (no : ¬ Region.Descends r ((oldAt Z.A x).raw ∘ Region.point)
      (vertex ((Z.broad h).piece ((Z.broad h).slot k (.inl x))) x hx)) :
    ∃ (S : Finset (Set R.Index)) (v : Set R.Index → Bool), S.card ≤ 3200000008 ∧
      ∀ c, (∀ i ∈ S, c i = v i) → (Z.mainDraw h j c).Every (fun a =>
        D.links.Pays r (1/10^160) F a.P x y ∧ D.links.Pays r (1/10^160) F a.P y x) := by
  let T := Z.broad h
  let i := T.slot k (.inl x)
  let d := T.slot k (.inl y)
  let K := (T.piece i).mainKey r (j false) (.inl x)
  let L := (T.piece d).mainKey r (j false) (.inl y)
  have ne : K ≠ L :=
    E.distinct_keys (T.wide i) isClosed_Icc (T.size i) hx hy (T.here k (.inl x)) _ (j false)
  let pick : Set R.Index → Bool := fun q => decide (q = K)
  refine ⟨{K,L},pick,?_,?_⟩
  · simp [ne]
  intro c hc
  have on : c K = true := by simpa [pick] using hc K (by simp)
  have off : c L = false := by simpa [pick,ne.symm] using hc L (by simp)
  apply Draw.every_map
  exact fun a => (Z.mainRun h (j false) c).pays a k E hx pad flat other no on off rfl

#print axioms mainDraw
#print axioms mainDraw_valid
#print axioms mainDraw_bound
#print axioms mainDraw_success

end GNRS.Column.Root.Contour.Stage
