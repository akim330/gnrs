import Proofs.Combinatorics.GNRSColumnSeparationJoint
import Proofs.Combinatorics.GNRSColumnStage

/-!
# Main choice conditional on the tiling offsets

Each cell coin is shared throughout the column space. The realization
is a legal change for the chosen next scale. On a pair failing a
descent test, prescribing the two distinct coins already gives a
successful outcome for every possible interpolation table.
-/

noncomputable section
open scoped Classical
set_option maxRecDepth 4000
namespace GNRS.Column.Root.Contour.Stage
open SimpleGraph Problem Separation Links.Schedule

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {l : V → V → ℝ} {o : V}
  {R : Root G l o} {D : R.Contour} {F : R.Duo} {r s M t : ℝ} {x y : V}
  {n : ℕ} (Z : D.Stage F r s M n) (h : Noises Bool n) (j : Fin (n+1))

/-- A separate finite noise table per component, after the coin draw. -/
theorem mainRun (c : Set R.Index → Bool) : MainRun Z.A (Z.broad h) j c :=
  ⟨Z.pos,Z.count⟩

def mainTables (c : Set R.Index → Bool) : Draw R.Change :=
  let H := Z.mainRun h j c
  let T := Z.broad h
  (T.tables H.I).map fun draw => mainChange F Z.A (T.collect H.award draw)

/-- The conditional draw for fixed height and radial offsets. -/
def mainLaw : Draw R.Change :=
  (Draw.coins (Set R.Index)).bind (Z.mainTables h j)

theorem main_valid : (Z.mainLaw h j).Every (D.Advances r s F) := by
  apply Draw.every_bind
  intro c
  apply Draw.every_map
  exact fun draw => Z.main_legal ((Z.mainRun h j c).joint draw s)

/-- No height loss on the second plane. Conditional on avoiding the
main tiling boundaries, no further grid loss occurs in this estimate. -/
theorem main_bound (ht : 0 ≤ t) (rad : t ≤ r/10^58)
    (avoid : ¬ Boundary (Tiling.step (r/10^64) n) (point R x).2 t (h false))
    (same : D.links.Together F x t) :
    (Z.mainLaw h j).prob (fun b => ¬ D.links.Together b.next x t) ≤
      ((1 : ℝ) * (6*(Region.generations (1/10^26)+1)+1 : ℕ) + 1)^2 *
        (4*(t/(1/10^70)) + r/n) / (r/10^56) := by
  apply Draw.bind_upper
  intro c
  unfold mainTables
  dsimp only
  rw [Draw.prob_map]
  refine le_trans (Draw.prob_mono _ ?_) ((Z.mainRun h j c).stability ht rad avoid (same 0))
  intro a fail ok
  exact fail (main_together Z.A _ same ok)

/-- Conditional chance of the main success event. Only two coins
are prescribed, independent of the total number of cells. -/
theorem main_success (k : (Z.broad h).Levels) (E : D.Eligible F r x y)
    (hx : (point R x).2 ∈ (Z.broad h).band k) (hy : (point R y).2 ∈ (Z.broad h).band k)
    (pad : let T := Z.broad h
           let S := T.piece (T.slot k (.inl x))
           S.padded (Tiling.low (r/1000) j (S.b (.inl x))) (r/1000) (r/1000/50) (.inl x))
    (flat : Region.Plateau r (1/10^70) ((Z.broad h).low k) (point R x).2)
    (other : Region.Plateau r (1/10^70) ((Z.broad h).low k) (point R y).2)
    (no : ¬ Region.Descends r ((oldAt Z.A x).raw ∘ Region.point)
      (vertex ((Z.broad h).piece ((Z.broad h).slot k (.inl x))) x hx)) :
    1/4 ≤ (Z.mainLaw h j).prob (fun b =>
      D.links.Pays r (1/10^160) F b.P x y ∧ D.links.Pays r (1/10^160) F b.P y x) := by
  let T := Z.broad h
  let i := T.slot k (.inl x)
  let d := T.slot k (.inl y)
  let K := (T.piece i).mainKey r j (.inl x)
  let L := (T.piece d).mainKey r j (.inl y)
  have ne : K ≠ L :=
    E.distinct_keys (T.wide i) isClosed_Icc (T.size i) hx hy (T.here k (.inl x)) _ j
  let pick : Set R.Index → Bool := fun q => decide (q = K)
  have count : ({K,L} : Finset (Set R.Index)).card ≤ 2 := by simp [ne]
  have event := Draw.coin_event (Set R.Index) _ pick count
  let good := fun c : Set R.Index → Bool => ∀ i ∈ ({K,L} : Finset _), c i = pick i
  have chance : 1/4 ≤ 1 * (Draw.coins (Set R.Index)).prob good := by
    rw [one_mul,show (1:ℝ)/4 = ((2:ℝ)^2)⁻¹ by norm_num]
    exact event
  refine chance.trans (Draw.prob_bind_ge _ _ _ good ?_)
  intro c hc
  have on : c K = true := by simpa [pick] using hc K (by simp)
  have off : c L = false := by simpa [pick,ne.symm] using hc L (by simp)
  unfold mainTables
  dsimp only
  rw [Draw.prob_map]
  exact (Draw.prob_all _ (fun a =>
    (Z.mainRun h j c).pays a k E hx pad flat other no on off rfl)).ge

#print axioms mainRun
#print axioms mainTables
#print axioms mainLaw
#print axioms main_valid
#print axioms main_bound
#print axioms main_success

end GNRS.Column.Root.Contour.Stage
