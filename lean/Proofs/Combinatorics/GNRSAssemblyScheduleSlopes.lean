import Proofs.Combinatorics.GNRSAssemblyScheduleBumps
import Proofs.Combinatorics.GNRSAssemblyScheduleFrozen

/-!
# Conditioning on a fresh launch block

The sampler's selected level need not be affine in all randomness.
After fixing the other launches, its incoming pair and old mean are
fixed. The newly selected positive slot is therefore affine in each
individual grid coordinate at that launch. The slope can be read
from the unscaled noise and divided by the single list constant.
-/

noncomputable section
namespace GNRS.Assembly.Schedule
open Finset SimpleGraph Metric Slots

variable {V : Type*} [Fintype V] [PseudoMetricSpace V] {m n k : ℕ}
  {G : SimpleGraph V} {T : Decomposition G n} {J : Finset ℤ}
  {h : V → ℝ} {o : V} {η L r : ℝ}

/-- An affine coordinate with all other grid variables fixed. This
identity also applies to labels which do not occur at the given point. -/
theorem noise_fiber (h : V → ℝ) (label : ℤ → V → V) (η : ℝ) (x : V)
    (j : Index V J) (rest : {i // i ≠ j} → Fin (8*k)) :
    ∃ b : ℝ, ∀ t : Fin (8*k),
      noise h label η ((Equiv.funSplitAt j (Fin (8*k))).symm (t,rest)) x =
        slope h label η x j * grid t + b := by
  refine ⟨h x + ∑ i : {i // i ≠ j}, slope h label η x i.val * grid (rest i),?_⟩
  intro t
  rw [noise,Fintype.sum_eq_add_sum_subtype_ne _ j]
  have here : (Equiv.funSplitAt j (Fin (8*k))).symm (t,rest) j = t := by
    simp [Equiv.funSplitAt_symm_apply]
  have off (i : {i // i ≠ j}) : (Equiv.funSplitAt j (Fin (8*k))).symm (t,rest) i.val = rest i := by
    rw [Equiv.funSplitAt_symm_apply,dite_eq_right i.property]
  simp only [here,off]
  ring

/-- The launch distance scalar on the entire host. -/
def height (T : Decomposition G n) (o : V) (b : Fin (n+1)) (x : V) :=
  infDist x (T.launchSet o b)

/-- Independent coefficient blocks are indexed by the original bags,
since each bag has just one preceding station. The partitions may be
shared among all launches. -/
def perturb (T : Decomposition G n) (o : V) (label : ℤ → V → V) (η L : ℝ)
    (w : Fin (n+1) → Block V J k) (b : Fin (n+1)) (x : V) :=
  noise (height T o b) label η (w b) x / L

theorem perturb_zero (label : ℤ → V → V) (he : 0 ≤ η) (L : ℝ)
    (w : Fin (n+1) → Block V J k) (b : Fin (n+1)) (x : V) (hx : x ∈ T.launchSet o b) :
    perturb T o label η L w b x = 0 := by
  rw [perturb,noise_zero (show height T o b x = 0 from infDist_zero_of_mem hx) label he,
    zero_div]

theorem perturb_lip (T : Decomposition G n) (o : V) (label : ℤ → V → V)
    (he : 0 ≤ η) (hL : 0 < L) (w : Fin (n+1) → Block V J k)
    (b : Fin (n+1)) (x y : V) :
    |perturb T o label η L w b x - perturb T o label η L w b y| ≤
      3 / L * dist x y := by
  have inc (x y) : |height T o b x - height T o b y| ≤ dist x y := by
    rw [← Real.dist_eq]
    exact ((lipschitz_infDist_pt (T.launchSet o b)).dist_le_mul x y).trans (by simp)
  rw [perturb,perturb,← sub_div,abs_div,abs_of_pos hL,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (noise_lip inc label he (w b) x y) hL.le

namespace Plan
variable (D : Plan T m h o)

/-- One arbitrary fresh block changes neither the selected pair nor
its mean. Only its own perturbation remains in the observed level. -/
theorem level_fiber (label : ℤ → V → V) (η L : ℝ) (w : Fin (n+1) → Block V J k)
    (b : Fin (n+1)) (x : V) :
    ∃ c : ℝ, ∀ u : Block V J k,
      D.level (perturb T o label η L (Function.update w b u)) b x =
        c + noise (height T o b) label η u x / L := by
  let v := perturb T o label η L w
  refine ⟨h x + (D.incoming v b).center (D.chosen v b) x,fun u => ?_⟩
  have past (i) (hi : i < b) : perturb T o label η L (Function.update w b u) i = v i := by
    funext y
    rw [perturb,Function.update_of_ne hi.ne]
    rfl
  rw [D.level_eq,chosen,D.incoming_eq _ v b past,perturb,Function.update_self,← add_assoc]
  rfl

/-- Convert a slope of the perturbation into the exact premise of the
simultaneous finite-grid estimate, even for an adaptively chosen slot. -/
theorem steep (label : ℤ → V → V) (η : ℝ) (hL : 0 < L)
    (w : Fin (n+1) → Block V J k) (b : Fin (n+1)) (x y : V)
    (j : Index V J)
    (large : 8 * (k : ℝ) * r * L ≤
      slope (height T o b) label η x j - slope (height T o b) label η y j) :
    Steep k r (fun u =>
      D.level (perturb T o label η L (Function.update w b u)) b x -
      D.level (perturb T o label η L (Function.update w b u)) b y) := by
  obtain ⟨cx,fx⟩ := D.level_fiber label η L w b x
  obtain ⟨cy,fy⟩ := D.level_fiber label η L w b y
  refine ⟨j,fun rest => ?_⟩
  obtain ⟨bx,gx⟩ := noise_fiber (height T o b) label η x j rest
  obtain ⟨by',gy⟩ := noise_fiber (height T o b) label η y j rest
  refine ⟨_,cx - cy + (bx - by') / L,
    ((le_div_iff₀ hL).mpr large).trans (le_abs_self _),?_⟩
  intro t
  dsimp only
  rw [fx,fy,gx,gy]
  ring

/-- The coefficient indexed by `none` tests displacement from the
launch station. The tested point may lie at retirement. -/
theorem steep_launch (label : ℤ → V → V) (η : ℝ) (hL : 0 < L) (hk : 0 < k)
    (w : Fin (n+1) → Block V J k) (b : Fin (n+1)) (x y : V)
    (hy : y ∈ T.launchSet o b) :
    Steep k (height T o b x / (8 * k * L)) (fun u =>
      D.level (perturb T o label η L (Function.update w b u)) b x -
      D.level (perturb T o label η L (Function.update w b u)) b y) := by
  apply D.steep label η hL w b x y none
  rw [slope,slope,show height T o b y = 0 from infDist_zero_of_mem hy,sub_zero]
  field_simp
  exact le_rfl

end Plan

/-- Coefficient in the second retirement test, before division by `L`. -/
def gapSlope (k : ℕ) (α η : ℝ) := α * η / 12 / (8 * k)

namespace Plan
variable (D : Plan T m h o)

/-- One common padded part supplies the second possible large slope.
For a near point take the launch coefficient. For a far point its
label differs from the distinguished label, so that the coefficient
of the latter contributes only at `x`. -/
theorem steep_gap (label : ℤ → V → V) {α t : ℝ}
    (ha : 0 < α) (ha' : α ≤ 1/8) (he : 0 < η) (he' : η ≤ 1) (hL : 0 < L) (hk : 0 < k)
    (w : Fin (n+1) → Block V J k) (b : Fin (n+1)) (x y : V)
    (ht : 0 < t) (mon : t ≤ height T o b x)
    (cases : t/2 ≤ height T o b x - height T o b y ∨ η * height T o b x < dist x y)
    (z : J) (lo : 2^z.val ≤ height T o b x) (hi : height T o b x < 2 * 2^z.val)
    (diam : ∀ p q, label z.val p = label z.val q → dist p q ≤ η * 2^z.val)
    (pad : ∀ v, dist x v ≤ α * (η * 2^z.val) → label z.val v = label z.val x) :
    Steep k (gapSlope k α η * t / L) (fun u =>
      D.level (perturb T o label η L (Function.update w b u)) b x -
      D.level (perturb T o label η L (Function.update w b u)) b y) := by
  have target : 8 * (k : ℝ) * (gapSlope k α η * t / L) * L = α * η / 12 * t := by
    unfold gapSlope
    field_simp
  rcases cases with near | far
  · apply D.steep label η hL w b x y none
    rw [target,slope,slope]
    have small := (mul_le_of_le_one_right ha.le he').trans ha'
    linarith only [near,ht,mul_le_mul_of_nonneg_right small ht.le]
  · let i := Fintype.equivFin V (label z.val x)
    have ne : Fintype.equivFin V (label z.val y) ≠ i := by
      intro eq
      have same := (Fintype.equivFin V).injective eq
      exact far.not_ge ((diam x y same.symm).trans (mul_le_mul_of_nonneg_left lo he.le))
    apply D.steep label η hL w b x y (some (z,i))
    rw [target,slope,slope,ite_eq_left (show Fintype.equivFin V (label z.val x) = i from rfl),
      ite_eq_right ne,sub_zero]
    have amp := bump_spec (h := height T o b) he.le he' ha.le ha' lo hi diam pad
    exact (mul_le_mul_of_nonneg_left mon (by positivity)).trans amp.1

end Plan

#print axioms noise_fiber
#print axioms perturb_zero
#print axioms perturb_lip
#print axioms Plan.level_fiber
#print axioms Plan.steep
#print axioms Plan.steep_launch
#print axioms Plan.steep_gap
end GNRS.Assembly.Schedule
