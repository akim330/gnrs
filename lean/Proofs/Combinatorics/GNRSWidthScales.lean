import Proofs.Combinatorics.GNRSWidthIndices

/-!
# Finite scale data for all comparisons

The interpolated height at a vertex of a shortest path is determined
by the two endpoints and its distance from the start. It therefore
suffices to choose one scale for every ordered triple of vertices,
including triples which never occur on a common geodesic. A second
finite list supplies the scales for bracketing closed balls.
-/

noncomputable section
open scoped Classical
namespace GNRS.Width
open SimpleGraph Problem Assembly Finset

variable {V : Type*} {G : SimpleGraph V} {n k : ℕ} {l : V → V → ℝ}
  {T : Decomposition G n} {a : ℝ} {h : V → ℝ}

/-- The interpolated value when the third argument is on the
geodesic from the first argument to the second. -/
def linear (d : V → V → ℝ) (h : V → ℝ) (x y z : V) : ℝ :=
  h x + (h y - h x) / d x y * d x z

/-- The scale data needed for the finite marker construction. -/
structure Scales (d : V → V → ℝ) (h : V → ℝ) (k : ℕ) (I : Finset ℤ) : Prop where
  ball : ∀ x y, 0 < d x y → ∃ j ∈ I, d x y ≤ (2 : ℝ)^j ∧ (2 : ℝ)^j ≤ 2 * d x y
  path : ∀ x y z, 0 < |linear d h x y z - h z| → ∃ j ∈ I,
    100 * coverBound k * (2 : ℝ)^j ≤ |linear d h x y z - h z| ∧
    |linear d h x y z - h z| ≤ 200 * coverBound k * (2 : ℝ)^j

theorem scales [Fintype V] (d : V → V → ℝ) (h : V → ℝ) (k : ℕ) :
    ∃ I, Scales d h k I := by
  have choose (r : ℝ) : ∃ z : ℤ, 0 < r → (2 : ℝ)^z ≤ r ∧ r < 2 * (2 : ℝ)^z := by
    by_cases hr : 0 < r
    · obtain ⟨z, lo, hi⟩ := exists_mem_Ico_zpow hr (by norm_num : (1 : ℝ) < 2)
      rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, mul_comm] at hi
      exact ⟨z, fun _ => ⟨lo, hi⟩⟩
    · exact ⟨0, fun e => (hr e).elim⟩
  choose z hz using choose
  let f := fun p : V × V => z (d p.1 p.2) + 1
  let A : ℝ := 100 * coverBound k
  have ha : 0 < A := by unfold A; linarith only [cover_pos k]
  let g := fun p : V × V × V => z (|linear d h p.1 p.2.1 p.2.2 - h p.2.2| / A)
  refine ⟨univ.image f ∪ univ.image g, ?_, ?_⟩
  · intro x y pos
    obtain ⟨lo, hi⟩ := hz _ pos
    refine ⟨_, mem_union_left _ (mem_image_of_mem f (mem_univ (x, y))), ?_⟩
    dsimp only [f]
    rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
    constructor <;> linarith only [lo, hi]
  · intro x y v pos
    obtain ⟨lo, hi⟩ := hz _ (div_pos pos ha)
    refine ⟨_, mem_union_right _ (mem_image_of_mem g (mem_univ (x, y, v))), ?_⟩
    have lo' := (le_div_iff₀ ha).mp lo
    have hi' := (div_lt_iff₀ ha).mp hi
    dsimp only [g, A] at *
    constructor <;> linarith only [lo', hi']

/-- The graph data, the finite choice of exponents, and the
connected colored cover available at each such exponent. -/
structure Display (T : Decomposition G n) (l : V → V → ℝ) (h : V → ℝ) (k : ℕ) (a : ℝ) where
  gc : G.Connected
  hl : Lengths G l
  lip : ∀ x y, |h x - h y| ≤ distance G l x y
  pos : 0 < a
  small : a ≤ 1 / 4
  width : ∀ i, (T.bag i).ncard ≤ k
  levels : Finset ℤ
  include_scales : Scales (distance G l) h k levels
  cover : ∀ j : ℤ, Cover T (distance G l) k ((2 : ℝ)^j)

theorem display [Fintype V] (gc : G.Connected) (hl : Lengths G l)
    (lip : ∀ x y, |h x - h y| ≤ distance G l x y) (pos : 0 < a) (small : a ≤ 1 / 4)
    (width : ∀ i, (T.bag i).ncard ≤ k) : Nonempty (Display T l h k a) := by
  obtain ⟨I, hi⟩ := scales (distance G l) h k
  exact ⟨gc, hl, lip, pos, small, width, I, hi,
    fun _ => Classical.choice (connected_cover gc hl width (by positivity))⟩

#print axioms scales
#print axioms Display
#print axioms display

end GNRS.Width
