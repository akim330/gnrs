import Proofs.Combinatorics.GNRSColumnMass
import Proofs.Combinatorics.GNRSColumnGeometryTree
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The full radial law on positive real weighted trees

For a common root, the Gromov product is exactly the height at which
the two root paths diverge. At threshold t group active vertices whose
product exceeds t. Every directed loss from x in a directed ball of
radius r uses the same half-open interval of length r/2. This includes
the singleton graph and the single-column case of §3.2.
-/

noncomputable section
namespace GNRS.Column
open SimpleGraph Problem MeasureTheory Trace

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {l : V → V → ℝ}

/-- At each threshold, use the components above it. The minimum
inequality for products supplies exactly the needed transitivity. -/
def treeSystem (tree : G.IsTree) (hl : Lengths G l) (o : V) : System V ℝ where
  μ := volume
  rel t x y := t < (distance G l o x + distance G l o y - distance G l x y) / 2
  meas _ _ := measurableSet_Iio
  symm := by
    intro t x y h
    rw [hl.dist_symm tree.connected y x, add_comm]
    exact h
  trans := by
    intro t x y z h k
    exact (lt_min h k).trans_le (min_product_le tree hl o x y z)

variable (tree : G.IsTree) (hl : Lengths G l) (o : V)

lemma tree_active (x : V) (t : ℝ) :
    (treeSystem tree hl o).active t x ↔ t < distance G l o x := by
  simp only [System.active, treeSystem, hl.dist_zero tree.connected]
  constructor <;> intro h <;> linarith

/-- A single oriented drop is a half-open interval. Equality at the
lower end belongs to the drop even when several heights coincide. -/
lemma tree_interval (x y : V) :
    (treeSystem tree hl o).loss x {y} =
      Set.Ico ((distance G l o x + distance G l o y - distance G l x y) / 2)
        (distance G l o x) := by
  ext t
  simp only [System.loss, Set.mem_ofPred_eq, tree_active, Set.mem_singleton_iff,
    exists_eq_left, Set.mem_Ico]
  rw [and_comm]
  exact and_congr (not_lt) Iff.rfl

lemma tree_drop (x y : V) :
    (treeSystem tree hl o).μ ((treeSystem tree hl o).loss x {y}) ≠ ⊤ ∧
    (treeSystem tree hl o).drop x y =
      (distance G l x y + distance G l o x - distance G l o y) / 2 := by
  rw [System.drop, tree_interval]
  dsimp only [treeSystem]
  rw [Real.volume_Ico, Real.volume_real_Ico_of_le
    (by linarith only [hl.triangle tree.connected o x y])]
  exact ⟨ENNReal.ofReal_ne_top, by ring⟩

/-- All possible witnesses lie in the same threshold interval.
The measure bound still works at radius zero, where it is empty. -/
theorem tree_variation :
    DirectedVariation (treeSystem tree hl o).law (distance G l) (distance G l o)
      Set.univ (1 / 2) := by
  apply System.variation _ _ _ _ (by norm_num)
  intro x r _
  have sub : (treeSystem tree hl o).loss x
      {y | distance G l x y + distance G l o x - distance G l o y ≤ r} ⊆
      Set.Ico (distance G l o x - r / 2) (distance G l o x) := by
    rintro t ⟨hx, y, hy, hxy⟩
    refine ⟨?_, (tree_active tree hl o x t).mp hx⟩
    change distance G l x y + distance G l o x - distance G l o y ≤ r at hy
    change ¬ t < (distance G l o x + distance G l o y - distance G l x y) / 2 at hxy
    linarith only [hy, le_of_not_gt hxy]
  refine (measure_mono sub).trans ?_
  dsimp only [treeSystem]
  rw [Real.volume_Ico]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- Every finite tree has the sharp distance constant one. This proof
uses neither a planar embedding nor any hypothesis on executions. -/
theorem radialLaw_tree (h : G.IsTree) : RadialLaw G 1 (1 / 2) := by
  intro gc l hl o
  let A := treeSystem h hl o
  have ids (x y : V) : A.law.oneMass x - A.law.oneMass y =
      distance G l o x - distance G l o y ∧ A.law.cost x y = distance G l x y := by
    obtain ⟨fx, dx⟩ := tree_drop h hl o x y
    obtain ⟨fy, dy⟩ := tree_drop h hl o y x
    obtain ⟨hm, hc⟩ := A.pair x y fx fy
    change A.drop x y = _ at dx
    change A.drop y x = _ at dy
    rw [hl.dist_symm gc y x] at dy
    constructor <;> linarith only [dx, dy, hm, hc]
  exact ⟨A.law, fun x y => (ids x y).1, fun x y => (ids x y).2.le,
    fun x y => by rw [one_mul, (ids x y).2], tree_variation h hl o⟩

#print axioms tree_active
#print axioms tree_interval
#print axioms tree_drop
#print axioms tree_variation
#print axioms radialLaw_tree

end GNRS.Column
