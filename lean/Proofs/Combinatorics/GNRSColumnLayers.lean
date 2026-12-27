import Proofs.Combinatorics.GNRSColumnPortals
import Proofs.Combinatorics.GNRSColumnPrefix

/-!
# One finite system of noisy formulas for all columns of a component

Use the component set itself as a key. Equal ancestors use the same
portals and the same noises. Each chain views the finite table via a
slot injection. Unused coordinates remain in the uniform product.
-/

noncomputable section
open scoped Classical
namespace GNRS.Column.Root.Contour.Region
open SimpleGraph Links Interpolation

variable {V : Type*} {G : SimpleGraph V} {l : V → V → ℝ} {o : V}
  {R : Root G l o} {D : R.Contour} {I : Set ℝ}
  {S : Region D I} {i j : R.Index} {s t r : ℝ}

variable (A : Data S.Point) {n m : ℕ}

/-- The radial threshold at a depth n. -/
def threshold (n : ℕ) := (n : ℝ) * A.δ

/-- Depth uses the entire column and is independent of noise. -/
def depth (i : R.Index) := ⌊S.b i / A.δ⌋₊

/-- A finite upper bound even for columns outside the component. -/
def limit := ⌊S.B / A.δ⌋₊

lemma bound (i : R.Index) : depth A i ≤ limit A :=
  Nat.floor_mono (div_le_div_of_nonneg_right (D.links.capped_le ..) A.pos.le)

lemma next_threshold (n : ℕ) : threshold A (n+1) = threshold A n + A.δ := by
  simp [threshold,add_mul]

lemma below (i : R.Index) : threshold A (depth A i) ≤ S.b i := by
  have nn : 0 ≤ S.b i := by rw [S.radial_dist]; exact dist_nonneg
  exact (le_div_iff₀ A.pos).mp (Nat.floor_le (div_nonneg nn A.pos.le))

lemma above (i : R.Index) : S.b i < threshold A (depth A i) + A.δ := by
  have h := (div_lt_iff₀ A.pos).mp (Nat.lt_floor_add_one (S.b i / A.δ))
  simpa [threshold,depth,add_mul] using h

lemma increasing : Monotone (threshold A) :=
  fun _ _ h => mul_le_mul_of_nonneg_right (by exact_mod_cast h) A.pos.le

/-- Width restriction from the interpolation theorem. -/
def Thin := 1000000*S.a ≤ A.ζ*A.δ

variable {A}
lemma Thin.width (h : Thin A) : 1000000*S.a ≤ A.δ :=
  le_trans h (by simpa using mul_le_mul_of_nonneg_right A.small.le A.pos.le)

lemma Thin.positive (h : Thin A) (n : ℕ) : S.a/2 < threshold A (n+1) := by
  have hn : 0 ≤ threshold A n := mul_nonneg (Nat.cast_nonneg _) A.pos.le
  rw [next_threshold]
  linarith only [h.width,hn,S.band.pos]

lemma Thin.dichotomy (h : Thin A) (n : ℕ) :
    threshold A n = 0 ∨ S.a/2 < threshold A n := by
  cases n with
  | zero => left; simp [threshold]
  | succ n => exact .inr (h.positive n)

variable (A)
/-- Keys of the global table, including unused entries. -/
abbrev Key := (Fin (limit A + 1) × Bool × Fin 3) × Set R.Index

abbrev Table (m : ℕ) := Separation.Noises (Key A) m

/-- Prefix through n in column i uses exactly the ancestor keys.
All choices are shared whenever the components coincide. -/
def grid (hm : 0 < m) (i : R.Index) (n : ℕ) (hn : n ≤ limit A) :
    Grid A (Key A) m n where
  portal j k := S.mid (S.port (threshold A j) i k)
  slot d := ((⟨min d.1 (limit A), Nat.lt_succ_of_le (min_le_right _ _)⟩, d.2),
    S.node (threshold A d.1) i)
  distinct d e hd he eq := by
    have same := congrArg (fun t : Key A => t.1.1.val) eq
    simp only [min_eq_left (hd.trans hn), min_eq_left (he.trans hn)] at same
    exact Prod.ext same (congrArg (fun t : Key A => t.1.2) eq)
  step := A.q / m
  pos := div_pos A.qpos (by exact_mod_cast hm)
  width := div_mul_cancel₀ _ (by exact_mod_cast hm.ne')

def chain (hm : 0 < m) (a : Table A m) (i : R.Index) :=
  (grid A hm i (limit A) le_rfl).nodes a

/-- Evaluated along a column's own chain. -/
def Q (hm : 0 < m) (a : Table A m) (x : S.Point) :=
  value (chain A hm a x.col) (depth A x.col) x

/-- The global name contains the node key as well as the local name. -/
def label (hm : 0 < m) (a : Table A m) (x : S.Point) :=
  let d := pick (chain A hm a x.col) (depth A x.col) x
  (d, S.node (threshold A d.1) x.col)

variable {A} (hm : 0 < m) (a : Table A m)

lemma shared (same : j ∈ S.node (threshold A n) i) :
    ∀ k ≤ n, chain A hm a i k = chain A hm a j k := by
  intro k hk
  have e : S.node (threshold A k) i = S.node (threshold A k) j :=
    high.eq (high.mono (increasing A hk) same)
  simp only [chain, grid, Grid.nodes, port, e]


/-- On every valid prefix, the interportal estimates give the two
deterministic spacing tests for interpolation. -/
theorem spaced (thin : Thin A) (here : S.Here i) (hi : threshold A n ≤ S.b i) :
    Spaced (chain A hm a i) n := by
  have step (j : ℕ) (hj : j < n) (k : Bool) :=
    S.parent here ((increasing A hj).trans hi) (thin.dichotomy j)
      (increasing A (Nat.le_succ _)) (thin.positive j) k
  constructor
  · intro j hj k
    obtain ⟨v,hv⟩ := (step j hj k).1
    refine ⟨v, hv.trans ?_⟩
    rw [next_threshold]
    linarith only [thin.width,S.band.pos]
  · intro j hj k v
    refine le_trans ?_ ((step j hj k).2 v)
    rw [next_threshold]
    linarith only [thin.width,S.band.pos]

/-- The value on every column of the component is accurate. -/
theorem accurate (thin : Thin A) (x : S.Point) (here : S.Here x.col) :
    |Q A hm a x - A.p x| ≤ 6*A.δ := by
  apply (spaced hm a thin here (below A x.col)).layer
  obtain ⟨k,hk⟩ := S.approach here (below A x.col) (thin.dichotomy _)
  refine ⟨k,(dist_triangle _ (S.mid x.col) x).trans ?_⟩
  change dist (S.mid (S.port _ _ k)) _ + _ ≤ _
  linarith only [hk, S.vertical x, above A x.col, thin.width, S.band.pos]

/-- Replace the formula at x by its ancestor at n, then move to
any representative i of that node. The name keeps its *own* component,
which may be at a depth strictly smaller than n. -/
theorem represent (x : S.Point) (same : x.col ∈ S.node (threshold A n) i)
    (old : Q A hm a x = value (chain A hm a x.col) n x ∧
      pick (chain A hm a x.col) (depth A x.col) x = pick (chain A hm a x.col) n x) :
    Q A hm a x = value (chain A hm a i) n x ∧
    label A hm a x = (pick (chain A hm a i) n x,
      S.node (threshold A (pick (chain A hm a i) n x).1) i) := by
  obtain ⟨hv,hp⟩ := prefix_eq (shared hm a same) x
  refine ⟨old.1.trans hv.symm, ?_⟩
  unfold label
  dsimp only
  rw [old.2, ← hp]
  exact congrArg (Prod.mk _) (high.eq
    (high.mono (increasing A (picked (chain A hm a i) n x).1) same)).symm

#print axioms bound
#print axioms next_threshold
#print axioms below
#print axioms above
#print axioms increasing
#print axioms Thin.width
#print axioms Thin.positive
#print axioms Thin.dichotomy
#print axioms grid
#print axioms shared
#print axioms spaced
#print axioms accurate
#print axioms represent
end GNRS.Column.Root.Contour.Region
