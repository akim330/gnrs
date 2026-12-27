import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Loss of length for a walk minimizing signed cost

This proves the scale induction (14) of §6 of `Research/GNRSChangingLengths.md`
from the geometric estimate (13) on walks satisfying (8). We use B = 32
and ζ = 1/1000. The ambient space can be the whole geometric graph. In
particular the walk type should include restrictions with endpoints in the
interiors of edges. The integration and replacement laws of such walks are
explicit inputs. There is no assumption that a minimum exists.

We keep the **full** signed cost fixed as the induction ranges over prefixes.
For a short subwalk we apply the induction hypothesis at the largest scale
strictly below both the current scale and the subwalk length. Thus the
subwalk always competes for the same cost as the original walk.
`Finset.induction_on_min` controls the sum of the discarded Lipschitz bounds,
`Real.abs_exp_sub_one_le` converts it to relative variation, and
`Finset.strongInductionOn` implements induction over initial segments.

The last section gives (16) and (17). For (17) the full list consists of
the scales strictly below the available mark R. Only the cumulative bound
in (4) is needed, with an integer m satisfying M < 2^m and λ(H_* + m) ≤ 1/4.
-/

noncomputable section
namespace GNRS.Changing
open Finset

variable {X : Type*} [MetricSpace X]

/-- A finite set of positive scales with ratio at least two, the cutoff
profiles ψ, and the external log weight g. Here rate is λ' and cap is λ.
The inequalities involving b are written with denominators cleared.
The smallness requirement on cap suffices for the two factors 64 and 6
in the bound for the logarithm of the discarded weight. -/
structure Scales (X : Type*) [MetricSpace X] where
  radii : Finset ℝ
  pos : ∀ r ∈ radii, 0 < r
  gap : ∀ r ∈ radii, ∀ s ∈ radii, r < s → 2 * r ≤ s
  b : ℝ
  b_pos : 0 < b
  ψ : ℝ → C(X, ℝ)
  ψ_nonneg : ∀ r ∈ radii, ∀ x, 0 ≤ ψ r x
  ψ_lip : ∀ r ∈ radii, ∀ x y, |ψ r x - ψ r y| * (b * r) ≤ dist x y
  τ : ℝ
  τ_nonneg : 0 ≤ τ
  τ_small : τ ≤ 1 / 1000
  cap : ℝ
  cap_small : 768 * cap ≤ τ * b
  rate : ℝ
  rate_nonneg : 0 ≤ rate
  rate_le : rate ≤ cap
  g : C(X, ℝ)
  g_lip : ∀ r ∈ radii, ∀ x y, |g x - g y| * (b * r) ≤ 4 * cap * dist x y

namespace Scales
variable (S : Scales X)

/-- The sum of cutoff profiles on the indicated list. -/
def mass (T : Finset ℝ) : C(X, ℝ) := ∑ r ∈ T, S.ψ r

/-- The reduced density on a list, which equals one on the empty list. -/
def density (T : Finset ℝ) : C(X, ℝ) :=
  ⟨fun x => Real.exp (-S.rate * S.mass T x),
    (continuous_const.mul (S.mass T).continuous).rexp⟩

/-- The objective always uses the full list. -/
def weight : C(X, ℝ) :=
  ⟨fun x => Real.exp (S.g x) * S.density S.radii x,
    S.g.continuous.rexp.mul (S.density S.radii).continuous⟩

/-- The list through R, including the endpoint. -/
def through (R : ℝ) : Finset ℝ := S.radii.filter (· ≤ R)

/-- Scales retained for the induction hypothesis on a short walk. -/
def finer (D : ℝ) : Finset ℝ := S.radii.filter (· < D)

/-- Logarithm of the product of the external and discarded factors. -/
def coarse (D : ℝ) (x : X) : ℝ :=
  S.g x - S.rate * S.mass (S.radii.filter (fun r => ¬ r < D)) x

/-- Normalize by the coarse factor at the start x, common to the two walks. -/
def normalized (D : ℝ) (x : X) : C(X, ℝ) := Real.exp (-S.coarse D x) • S.weight

private lemma mass_nonneg {T : Finset ℝ} (hT : T ⊆ S.radii) (x : X) :
    0 ≤ S.mass T x := by
  rw [mass, ContinuousMap.sum_apply]
  exact sum_nonneg fun r hr => S.ψ_nonneg r (hT hr) x

private lemma density_le_one {T : Finset ℝ} (hT : T ⊆ S.radii) (x : X) :
    S.density T x ≤ 1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr S.rate_nonneg) (S.mass_nonneg hT x))

private lemma mass_split (D : ℝ) (y : X) : S.mass (S.finer D) y +
    S.mass (S.radii.filter (fun r => ¬ r < D)) y = S.mass S.radii y := by
  simp only [mass, finer, ContinuousMap.sum_apply]
  exact sum_filter_add_sum_filter_not S.radii (· < D) (fun r => S.ψ r y)

/-- A dyadic tail has total Lipschitz constant at most twice the first
possible constant. The recursion doubles the lower cutoff after each term. -/
private lemma mass_lip (T : Finset ℝ) (hT : T ⊆ S.radii) (D : ℝ) (hD : 0 < D)
    (hl : ∀ r ∈ T, D ≤ r) (x y : X) :
    |S.mass T x - S.mass T y| * (S.b * D) ≤ 2 * dist x y := by
  induction T using Finset.induction_on_min generalizing D with
  | empty => simp [mass, dist_nonneg]
  | insert a U hmin ih =>
    have ha := hT (mem_insert_self a U)
    have hU : U ⊆ S.radii := fun _ hr => hT (mem_insert_of_mem hr)
    have hDa := hl a (mem_insert_self a U)
    have htail := ih hU (2 * a) (by linarith) (fun r hr =>
      S.gap a ha r (hU hr) (hmin r hr))
    have hnot : a ∉ U := fun h => (lt_irrefl a) (hmin a h)
    have hb := S.b_pos
    have heq : S.mass (insert a U) = S.ψ a + S.mass U := sum_insert hnot
    rw [heq, ContinuousMap.add_apply, ContinuousMap.add_apply, add_sub_add_comm]
    calc
      _ ≤ (|S.ψ a x - S.ψ a y| + |S.mass U x - S.mass U y|) * (S.b * a) :=
        mul_le_mul (abs_add_le _ _) (mul_le_mul_of_nonneg_left hDa hb.le)
          (by positivity) (by positivity)
      _ ≤ _ := by linarith only [S.ψ_lip a ha x y, htail]

/-- The coarse log weight changes by at most τ/2 on both competing walks. -/
private lemma coarse_bound {D : ℝ} (hD : 0 < D) {R : ℝ} (hR : R ∈ S.radii)
    (hDR : D ≤ R) {x y : X} (hxy : dist x y ≤ 64 * D) :
    |S.coarse D y - S.coarse D x| ≤ S.τ / 2 := by
  let T := S.radii.filter (fun r => ¬ r < D)
  have hb := S.b_pos
  have ht := S.rate_nonneg
  have hc := ht.trans S.rate_le
  have hdist : dist y x ≤ 64 * D := by rwa [dist_comm]
  have hsum := S.mass_lip T (filter_subset _ _) D hD
    (fun _ hr => le_of_not_gt (mem_filter.mp hr).2) y x
  have hg : |S.g y - S.g x| * (S.b * D) ≤ 4 * S.cap * dist y x :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hDR hb.le)
      (abs_nonneg _)).trans (S.g_lip R hR y x)
  apply le_of_mul_le_mul_right _ (mul_pos hb hD)
  unfold coarse
  rw [sub_sub_sub_comm, ← mul_sub]
  calc
    _ ≤ (|S.g y - S.g x| + S.rate * |S.mass T y - S.mass T x|) * (S.b * D) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      simpa only [abs_mul, abs_of_nonneg ht] using
        abs_sub _ (S.rate * (S.mass T y - S.mass T x))
    _ ≤ 6 * S.cap * dist y x := by
      linarith only [hg, mul_le_mul_of_nonneg_left hsum ht,
        mul_le_mul_of_nonneg_right S.rate_le (dist_nonneg (x := y) (y := x))]
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_left hdist hc,
        mul_le_mul_of_nonneg_right S.cap_small hD.le]

/-- The normalized full weight lies between the retained density minus τ
and 1 + τ. This also handles an empty retained list. -/
private lemma normalized_bound {D : ℝ} (hD : 0 < D) {R : ℝ} (hR : R ∈ S.radii)
    (hDR : D ≤ R) {x y : X} (hxy : dist x y ≤ 64 * D) :
    0 ≤ S.normalized D x y ∧ S.normalized D x y ≤ 1 + S.τ ∧
    S.density (S.finer D) y - S.τ ≤ S.normalized D x y := by
  have hlog := S.coarse_bound hD hR hDR hxy
  have he := Real.abs_exp_sub_one_le (hlog.trans (by linarith [S.τ_small]))
  have hvar : |Real.exp (S.coarse D y - S.coarse D x) - 1| ≤ S.τ := by linarith
  have hv : 0 < S.density (S.finer D) y := Real.exp_pos _
  have hu : S.density (S.finer D) y ≤ 1 := S.density_le_one (filter_subset _ _) y
  have heq : S.normalized D x y =
      Real.exp (S.coarse D y - S.coarse D x) * S.density (S.finer D) y := by
    change Real.exp (-S.coarse D x) * (Real.exp (S.g y) *
      Real.exp (-S.rate * S.mass S.radii y)) =
      Real.exp (S.coarse D y - S.coarse D x) * Real.exp (-S.rate * S.mass (S.finer D) y)
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← S.mass_split D y]
    congr 1
    unfold coarse
    ring
  rw [heq]
  refine ⟨mul_nonneg (Real.exp_pos _).le hv.le, ?_, ?_⟩
  · exact (mul_le_of_le_one_right (Real.exp_pos _).le hu).trans
      (by linarith [(abs_le.mp hvar).2])
  · linarith only [mul_le_mul_of_nonneg_right (abs_le.mp hvar).1 hv.le,
      mul_le_mul_of_nonneg_left hu S.τ_nonneg]

/-! ## Bounds at a mark from the cumulative part of (4) -/

/-- The part of availability used in §7. The list of radii is already
restricted to s < R, so the filter gives the strict interval in (4).
We need the upper bound on ψ only at the chosen mark x. -/
structure Mark (x : X) (d M H : ℝ) (m : ℕ) : Prop where
  positive : 0 < d
  unit : ∀ r ∈ S.radii, S.ψ r x ≤ 1
  band : M < (2 : ℝ) ^ m
  cumulative : S.mass (S.radii.filter (fun r => M * d < r)) x ≤ H
  small : S.cap * (H + m) ≤ 1 / 4

/-- In [d, 2^m d) there are at most m occupied scales, counting gaps
without expanding the list. Removing the smallest doubles the lower bound. -/
private lemma band_mass {x : X} (hψ : ∀ r ∈ S.radii, S.ψ r x ≤ 1)
    (T : Finset ℝ) (hT : T ⊆ S.radii) (m : ℕ) (d : ℝ)
    (hrange : ∀ r ∈ T, d ≤ r ∧ r < 2 ^ m * d) : S.mass T x ≤ m := by
  induction T using Finset.induction_on_min generalizing m d with
  | empty => simp [mass]
  | insert a U hmin ih =>
    have ha := hT (mem_insert_self a U)
    have hU : U ⊆ S.radii := fun _ hr => hT (mem_insert_of_mem hr)
    obtain ⟨hda, had⟩ := hrange a (mem_insert_self a U)
    cases m with
    | zero =>
      simp only [pow_zero, one_mul] at had
      exact (not_lt.mpr hda had).elim
    | succ m =>
      have htail : S.mass U x ≤ m := by
        apply ih hU m (2 * d)
        intro r hr
        refine ⟨(by linarith [S.gap a ha r (hU hr) (hmin r hr)]), ?_⟩
        rw [← mul_assoc, ← pow_succ]
        exact (hrange r (mem_insert_of_mem hr)).2
      have hnot : a ∉ U := fun h => (lt_irrefl a) (hmin a h)
      have heq : S.mass (insert a U) = S.ψ a + S.mass U := sum_insert hnot
      rw [heq, ContinuousMap.add_apply, Nat.cast_succ]
      linarith only [htail, hψ a ha]

/-- The cumulative bound controls scales above Md. The remaining scales
from D through Md have total mass at most m by the preceding count. -/
private lemma tail_mass {x : X} {d M H D : ℝ} {m : ℕ}
    (hx : S.Mark x d M H m) (hd : d ≤ D) :
    S.mass (S.radii.filter (fun r => ¬ r < D)) x ≤ H + m := by
  let T := S.radii.filter (fun r => ¬ r < D)
  have hT : T ⊆ S.radii := filter_subset _ _
  have hlarge : S.mass (T.filter (fun r => M * d < r)) x ≤ H := by
    refine le_trans ?_ hx.cumulative
    simp only [mass, ContinuousMap.sum_apply]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hT)
      (fun r hr _ => S.ψ_nonneg r (mem_filter.mp hr).1 x)
  have hsmall : S.mass (T.filter (fun r => ¬ M * d < r)) x ≤ m := by
    apply S.band_mass hx.unit _ (Subset.trans (filter_subset _ _) hT) m d
    intro r hr
    obtain ⟨hrT, hupper⟩ := mem_filter.mp hr
    exact ⟨hd.trans (le_of_not_gt (mem_filter.mp hrT).2),
      (le_of_not_gt hupper).trans_lt (mul_lt_mul_of_pos_right hx.band hx.positive)⟩
  have heq : S.mass (T.filter (fun r => M * d < r)) x +
      S.mass (T.filter (fun r => ¬ M * d < r)) x = S.mass T x := by
    simp only [mass, ContinuousMap.sum_apply]
    exact sum_filter_add_sum_filter_not T (fun r => M * d < r) (fun r => S.ψ r x)
  exact heq.symm.le.trans (add_le_add hlarge hsmall)

/-- When the external weight is one, the discarded factors have product
at least one half on the entire D-ball about the mark. -/
theorem marked_density {x y : X} {d M H D : ℝ} {m : ℕ}
    (hx : S.Mark x d M H m) (hg : S.g = 0) (hd : d ≤ D) (hy : dist x y ≤ D) :
    S.density (S.finer D) y ≤ 2 * S.weight y := by
  let T := S.radii.filter (fun r => ¬ r < D)
  have hT : T ⊆ S.radii := filter_subset _ _
  have hD := hx.positive.trans_le hd
  have hr := S.rate_nonneg
  have hb := S.b_pos
  -- Allocate one quarter of the exponent bound at the mark and one
  -- quarter for the variation of the tail over the entire ball.
  have hx0 : S.rate * S.mass T x ≤ 1 / 4 :=
    (mul_le_mul S.rate_le (S.tail_mass hx hd) (S.mass_nonneg hT x)
      (hr.trans S.rate_le)).trans hx.small
  have hdiff : (S.mass T y - S.mass T x) * (S.b * D) ≤ 2 * D := by
    have hlip := S.mass_lip T hT D hD (fun _ h => le_of_not_gt (mem_filter.mp h).2) y x
    rw [dist_comm y x] at hlip
    exact (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity : 0 ≤ S.b * D)).trans
      (hlip.trans (by linarith))
  have hrate : 8 * S.rate ≤ S.b := by
    linarith only [S.cap_small, S.rate_le, mul_le_mul_of_nonneg_right S.τ_small hb.le, hb]
  have hy0 : S.rate * S.mass T y ≤ 1 / 2 := by
    apply le_of_mul_le_mul_right _ (mul_pos hb hD)
    linarith only [mul_le_mul_of_nonneg_right hx0 (mul_pos hb hD).le,
      mul_le_mul_of_nonneg_left hdiff hr, mul_le_mul_of_nonneg_right hrate hD.le]
  have hhalf : 1 ≤ 2 * S.density T y := by
    change 1 ≤ 2 * Real.exp (-S.rate * S.mass T y)
    linarith only [hy0, Real.add_one_le_exp (-S.rate * S.mass T y)]
  have heq : S.weight y = S.density T y * S.density (S.finer D) y := by
    change Real.exp (S.g y) * Real.exp (-S.rate * S.mass S.radii y) =
      Real.exp (-S.rate * S.mass T y) * Real.exp (-S.rate * S.mass (S.finer D) y)
    rw [hg, ContinuousMap.zero_apply, Real.exp_zero, one_mul, ← Real.exp_add,
      ← S.mass_split D y, mul_add, add_comm]
  rw [heq, ← mul_assoc]
  exact le_mul_of_one_le_left (Real.exp_pos _).le hhalf

end Scales

variable {W : Type*}

/-- Walk data for the geometric problem. The functional ds integrates
against arclength. The functionals plus and minus integrate the positive
and negative parts of the signed cost ω. The three comparison laws only
need pointwise inequalities on the ball containing the walk. Their constants
work simultaneously for ds, ds − dh₀ and ds − (1 + ζ) dh₀.

The function H absorbs the coefficient of the height in the chosen cost.
`shortest` concerns only the original metric. `replace` is the additivity
identity for splicing a competitor in place of an arbitrary subwalk. -/
structure Walks (X W : Type*) [MetricSpace X] where
  src : W → X
  dst : W → X
  len : W → ℝ
  endpoint : ∀ p, dist (src p) (dst p) ≤ len p
  shortest : ∀ x y, ∃ p, src p = x ∧ dst p = y ∧ len p = dist x y
  ds : W → C(X, ℝ) →ₗ[ℝ] ℝ
  plus : W → C(X, ℝ) →ₗ[ℝ] ℝ
  minus : W → C(X, ℝ) →ₗ[ℝ] ℝ
  ω : W → C(X, ℝ) →ₗ[ℝ] ℝ
  decompose : ∀ p f, ω p f = plus p f - minus p f
  ds_one : ∀ p, ds p 1 = len p
  H : X → ℝ
  ω_one : ∀ p, ω p 1 = len p - (H (dst p) - H (src p))
  ds_mono : ∀ p f g, (∀ y, dist (src p) y ≤ len p → f y ≤ g y) → ds p f ≤ ds p g
  plus_le : ∀ p f g, (∀ y, dist (src p) y ≤ len p → f y ≤ g y ∧ 0 ≤ g y) →
    plus p f ≤ 3 * ds p g
  minus_le : ∀ p f g, (∀ y, dist (src p) y ≤ len p → f y ≤ g y ∧ 0 ≤ g y) →
    minus p f ≤ (1 / 1000) * ds p g
  subwalk : W → W → Prop
  replace : ∀ q p u, subwalk q p → src u = src q → dst u = dst q →
    ∃ v, src v = src p ∧ dst v = dst p ∧ ∀ f, ω v f + ω q f = ω p f + ω u f

namespace Walks
variable (G : Walks X W) (S : Scales X)

/-- Global minimality for the weighted signed objective, with all scales. -/
def Minimizes (p : W) : Prop :=
  ∀ q, G.src q = G.src p → G.dst q = G.dst p → G.ω p S.weight ≤ G.ω q S.weight

/-- Restriction preserves global minimality, including for signed costs. -/
theorem minimizes_subwalk {p q : W} (h : G.Minimizes S p) (hsub : G.subwalk q p) :
    G.Minimizes S q := by
  intro u hx hy
  obtain ⟨v, hvs, hvd, hcost⟩ := G.replace q p u hsub hx hy
  linarith only [h v hvs hvd, hcost S.weight]

/-- Length lost on the chosen list of scales, without any external weight. -/
def loss (T : Finset ℝ) (p : W) : ℝ := G.ds p (1 - S.density T)

private lemma len_nonneg (p : W) : 0 ≤ G.len p := dist_nonneg.trans (G.endpoint p)

/-- Bound how much the perturbed cost can decrease. Only the positive
part pays for lost density, and its coefficient is bounded by three. -/
private lemma lower_cost {p : W} {D R : ℝ} (hD : 0 < D) (hR : R ∈ S.radii)
    (hDR : D ≤ R) (hp : G.len p ≤ 64 * D)
    (hloss : G.loss S (S.finer D) p ≤ 2 * S.τ * G.len p) :
    G.ω p 1 - 10 * S.τ * G.len p ≤ G.ω p (S.normalized D (G.src p)) := by
  let f := S.normalized D (G.src p)
  let ν := S.density (S.finer D)
  have hpos : G.plus p (1 - f) ≤ 3 * G.ds p (1 - ν + S.τ • (1 : C(X, ℝ))) := by
    apply G.plus_le
    intro y hy
    have h := (S.normalized_bound hD hR hDR (hy.trans hp)).2.2
    have hu : ν y ≤ 1 := S.density_le_one (filter_subset _ _) y
    change 1 - f y ≤ 1 - ν y + S.τ * 1 ∧ 0 ≤ 1 - ν y + S.τ * 1
    change ν y - S.τ ≤ f y at h
    constructor <;> linarith only [S.τ_nonneg, hu, h]
  have hneg : G.minus p (f - 1) ≤ (1 / 1000) * G.ds p (S.τ • (1 : C(X, ℝ))) := by
    apply G.minus_le
    intro y hy
    have h := (S.normalized_bound hD hR hDR (hy.trans hp)).2.1
    change f y - 1 ≤ S.τ * 1 ∧ 0 ≤ S.τ * 1
    change f y ≤ 1 + S.τ at h
    constructor <;> linarith only [S.τ_nonneg, h]
  rw [map_sub, map_add, map_smul, smul_eq_mul, G.ds_one] at hpos
  rw [map_sub, map_smul, smul_eq_mul, G.ds_one] at hneg
  change G.ds p (1 - ν) ≤ _ at hloss
  change G.ω p 1 - 10 * S.τ * G.len p ≤ G.ω p f
  rw [G.decompose, G.decompose]
  linarith only [hpos, hneg, hloss, mul_nonneg S.τ_nonneg (G.len_nonneg p)]

/-- The competitor may lose all its density. Its cost can increase by at
most the entire negative part plus the variation of the positive part. -/
private lemma upper_cost {u : W} {D R : ℝ} (hD : 0 < D) (hR : R ∈ S.radii)
    (hDR : D ≤ R) (hu : G.len u ≤ 64 * D) :
    G.ω u (S.normalized D (G.src u)) ≤ G.ω u 1 + (1 / 1000 + 3 * S.τ) * G.len u := by
  let f := S.normalized D (G.src u)
  have hpos : G.plus u (f - 1) ≤ 3 * G.ds u (S.τ • (1 : C(X, ℝ))) := by
    apply G.plus_le
    intro y hy
    have h := (S.normalized_bound hD hR hDR (hy.trans hu)).2.1
    change f y - 1 ≤ S.τ * 1 ∧ 0 ≤ S.τ * 1
    change f y ≤ 1 + S.τ at h
    constructor <;> linarith only [S.τ_nonneg, h]
  have hneg : G.minus u (1 - f) ≤ (1 / 1000) * G.ds u 1 := by
    apply G.minus_le
    intro y hy
    have h : 0 ≤ f y := (S.normalized_bound hD hR hDR (hy.trans hu)).1
    change 1 - f y ≤ 1 ∧ (0 : ℝ) ≤ 1
    constructor <;> linarith only [h]
  rw [map_sub, map_smul, smul_eq_mul, G.ds_one] at hpos
  rw [map_sub, G.ds_one] at hneg
  change G.ω u f ≤ G.ω u 1 + (1 / 1000 + 3 * S.τ) * G.len u
  rw [G.decompose, G.decompose]
  linarith only [hpos, hneg]

/-- Cancel the common height term after comparing at the same
normalization. The slack in τ and ζ gives the short-window estimate (8). -/
theorem local_distance {p : W} (hmin : G.Minimizes S p) {D R : ℝ} (hD : 0 < D)
    (hR : R ∈ S.radii) (hDR : D ≤ R) (hp : G.len p ≤ 64 * D)
    (hloss : G.loss S (S.finer D) p ≤ 2 * S.τ * G.len p) :
    (9 / 10) * G.len p ≤ dist (G.src p) (G.dst p) := by
  obtain ⟨u, hx, hy, hu⟩ := G.shortest (G.src p) (G.dst p)
  have hlen : G.len u ≤ G.len p := hu.le.trans (G.endpoint p)
  have hopt : G.ω p (S.normalized D (G.src p)) ≤ G.ω u (S.normalized D (G.src u)) := by
    rw [hx, Scales.normalized, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hmin u hx hy) (Real.exp_pos _).le
  have h := (G.lower_cost S hD hR hDR hp hloss).trans
    (hopt.trans (G.upper_cost S hD hR hDR (hlen.trans hp)))
  rw [G.ω_one, G.ω_one, hx, hy] at h
  rw [← hu]
  linarith only [h, hlen, G.len_nonneg p,
    mul_le_mul_of_nonneg_right S.τ_small (G.len_nonneg p),
    mul_le_mul_of_nonneg_right S.τ_small (G.len_nonneg u)]

/-- Equation (8) for the current prefix. The subwalk relation in a
geometric application includes every restriction to a closed interval. -/
def Local (R : ℝ) (p : W) : Prop :=
  ∀ q, G.subwalk q p → G.len q ≤ 64 * R →
    (9 / 10) * G.len q ≤ dist (G.src q) (G.dst q)

/-- Equation (13), with C = C₄ and H = H_* in the note. It is required
only when (8) holds at the indicated scale, for each prefix separately. -/
def RecordEstimate (C H : ℝ) : Prop :=
  ∀ R ∈ S.radii, ∀ p, G.Local R p →
    let I := G.ds p (S.mass (S.through R))
    I ≤ C * (G.len p + R) + C / H * I

private lemma empty_loss (p : W) : G.loss S ∅ p = 0 := by
  have he : S.density ∅ = 1 := by
    ext x
    change Real.exp (-S.rate * S.mass ∅ x) = 1
    simp [Scales.mass]
  rw [loss, he, sub_self, map_zero]

/-- Absorb the feedback term in (13), then integrate the elementary
inequality 1 − exp(−t) ≤ t to obtain (14) at one scale. -/
private lemma loss_of_local {C H : ℝ} (hH : 0 < H) (hC : 2 * C ≤ H)
    (hsmall : 2 * S.cap * C ≤ S.τ) (hrec : G.RecordEstimate S C H)
    {R : ℝ} (hR : R ∈ S.radii) {p : W} (hp : G.Local R p) :
    G.loss S (S.through R) p ≤ S.τ * (G.len p + R) := by
  let M := S.mass (S.through R)
  have hM : 0 ≤ G.ds p M := by
    have h : G.ds p 0 ≤ G.ds p M := G.ds_mono p 0 M fun y _ =>
      S.mass_nonneg (filter_subset _ _) y
    rwa [map_zero] at h
  have hratio : C / H ≤ 1 / 2 := (div_le_iff₀ hH).mpr (by linarith)
  have hI : G.ds p M ≤ C * (G.len p + R) + C / H * G.ds p M := hrec R hR p hp
  have hbound : G.ds p M ≤ 2 * C * (G.len p + R) := by
    linarith only [hI, mul_le_mul_of_nonneg_right hratio hM]
  calc
    G.loss S (S.through R) p ≤ G.ds p (S.rate • M) := by
      apply G.ds_mono
      intro y _
      change 1 - Real.exp (-S.rate * M y) ≤ S.rate * M y
      linarith only [Real.add_one_le_exp (-S.rate * M y)]
    _ = S.rate * G.ds p M := by rw [map_smul, smul_eq_mul]
    _ ≤ S.cap * G.ds p M := mul_le_mul_of_nonneg_right S.rate_le hM
    _ ≤ S.cap * (2 * C * (G.len p + R)) :=
      mul_le_mul_of_nonneg_left hbound (S.rate_nonneg.trans S.rate_le)
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_right hsmall
        (add_nonneg (G.len_nonneg p) (S.pos _ hR).le)]

/-- Every nonempty list of scales strictly below D is the inclusive
prefix at its own maximum. This handles gaps in the dyadic list. -/
private lemma finer_prefix {D : ℝ} (h : (S.finer D).Nonempty) :
    ∃ r ∈ S.radii, r < D ∧ S.finer D = S.through r := by
  let r := (S.finer D).max' h
  have hr : r ∈ S.radii ∧ r < D := mem_filter.mp (max'_mem _ h)
  refine ⟨r, hr.1, hr.2, ?_⟩
  ext s
  constructor
  · intro hs
    exact mem_filter.mpr ⟨(mem_filter.mp hs).1, le_max' _ _ hs⟩
  · intro hs
    exact mem_filter.mpr ⟨(mem_filter.mp hs).1, (mem_filter.mp hs).2.trans_lt hr.2⟩

/-- The induction is on the list used in the loss bound, independently
of the full list used in `Minimizes`. Thus it applies to restrictions
without any change to their optimizing property. -/
private lemma loss_induction {C H : ℝ} (hH : 0 < H) (hC : 2 * C ≤ H)
    (hsmall : 2 * S.cap * C ≤ S.τ) (hrec : G.RecordEstimate S C H)
    (T : Finset ℝ) :
    ∀ R ∈ S.radii, T = S.through R → ∀ p, G.Minimizes S p →
      G.loss S T p ≤ S.τ * (G.len p + R) := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    intro R hR hT p hp
    subst T
    apply G.loss_of_local S hH hC hsmall hrec hR
    intro q hsub hlen
    -- Only positive lengths need a comparison with a shortest competitor.
    rcases (G.len_nonneg q).eq_or_lt with hz | hq
    · rw [← hz, mul_zero]
      exact dist_nonneg
    let D := min (G.len q) R
    have hD : 0 < D := lt_min hq (S.pos R hR)
    have hDR : D ≤ R := min_le_right _ _
    have hDl : D ≤ G.len q := min_le_left _ _
    have hshort : G.len q ≤ 64 * D := by
      unfold D
      rcases le_total (G.len q) R with hl | hl
      · rw [min_eq_left hl]
        linarith
      · rwa [min_eq_right hl]
    have hmin := G.minimizes_subwalk S hp hsub
    apply G.local_distance S hmin hD hR hDR hshort
    rcases (S.finer D).eq_empty_or_nonempty with hempty | hne
    · rw [hempty, G.empty_loss]
      exact mul_nonneg (mul_nonneg (by norm_num) S.τ_nonneg) hq.le
    -- The discarded list contains R even if the subwalk is very short.
    have hlt : S.finer D ⊂ S.through R := by
      have hle : S.finer D ⊆ S.through R := by
        intro s hs
        exact mem_filter.mpr ⟨(mem_filter.mp hs).1, (mem_filter.mp hs).2.le.trans hDR⟩
      apply (ssubset_iff_of_subset hle).mpr
      exact ⟨R, mem_filter.mpr ⟨hR, le_rfl⟩, fun hm =>
        (not_lt_of_ge hDR) (mem_filter.mp hm).2⟩
    obtain ⟨r, hr, hrd, heq⟩ := finer_prefix S hne
    have hf := ih (S.finer D) hlt r hr heq q hmin
    linarith only [hf, mul_le_mul_of_nonneg_left (hrd.le.trans hDl) S.τ_nonneg]

/-- Equation (14) for every inclusive prefix. The minimizer is for the
full weight, so even the scales above R may influence the chosen walk. -/
theorem prefix_loss {C H : ℝ} (hH : 0 < H) (hC : 2 * C ≤ H)
    (hsmall : 2 * S.cap * C ≤ S.τ) (hrec : G.RecordEstimate S C H)
    {p : W} (hp : G.Minimizes S p) {R : ℝ} (hR : R ∈ S.radii) :
    G.loss S (S.through R) p ≤ S.τ * (G.len p + R) :=
  G.loss_induction S hH hC hsmall hrec _ R hR rfl p hp

/-- Strict cutoffs at arbitrary nonnegative real numbers, as used in §7. -/
theorem finer_loss {C H : ℝ} (hH : 0 < H) (hC : 2 * C ≤ H)
    (hsmall : 2 * S.cap * C ≤ S.τ) (hrec : G.RecordEstimate S C H)
    {p : W} (hp : G.Minimizes S p) {D : ℝ} (hD : 0 ≤ D) :
    G.loss S (S.finer D) p ≤ S.τ * (G.len p + D) := by
  rcases (S.finer D).eq_empty_or_nonempty with he | hn
  · rw [he, G.empty_loss]
    exact mul_nonneg S.τ_nonneg (add_nonneg (G.len_nonneg p) hD)
  obtain ⟨r, hr, hrd, heq⟩ := finer_prefix S hn
  rw [heq]
  exact (G.prefix_loss S hH hC hsmall hrec hp hr).trans
    (mul_le_mul_of_nonneg_left (by linarith) S.τ_nonneg)

/-- Full signed-cost loss estimate (14), including the empty scale list.
R can be any nonnegative upper bound for the radii. -/
theorem total_loss {C H : ℝ} (hH : 0 < H) (hC : 2 * C ≤ H)
    (hsmall : 2 * S.cap * C ≤ S.τ) (hrec : G.RecordEstimate S C H)
    {p : W} (hp : G.Minimizes S p) {R : ℝ} (hR : 0 ≤ R)
    (hmax : ∀ r ∈ S.radii, r ≤ R) :
    G.loss S S.radii p ≤ S.τ * (G.len p + R) := by
  rcases S.radii.eq_empty_or_nonempty with he | hn
  · rw [he, G.empty_loss]
    exact mul_nonneg S.τ_nonneg (add_nonneg (G.len_nonneg p) hR)
  have hr := S.radii.max'_mem hn
  have hf := G.prefix_loss S hH hC hsmall hrec hp hr
  have he : S.through (S.radii.max' hn) = S.radii :=
    filter_eq_self.mpr fun r hm => le_max' _ r hm
  rw [he] at hf
  exact hf.trans (mul_le_mul_of_nonneg_left (by linarith [hmax _ hr]) S.τ_nonneg)

/-! ## From the loss estimate to distances at an available mark -/

/-- Equation (16) converted to a bound on original endpoint distance.
For a symmetric minimizer with external weight one, the shortened
arclength on the right is dᵐ. -/
theorem original_distance {C H : ℝ} (hH : 0 < H) (hC : 2 * C ≤ H)
    (hsmall : 2 * S.cap * C ≤ S.τ) (hrec : G.RecordEstimate S C H)
    {p : W} (hp : G.Minimizes S p) {R : ℝ} (hR : 0 ≤ R)
    (hmax : ∀ r ∈ S.radii, r ≤ R) :
    dist (G.src p) (G.dst p) ≤ (G.ds p (S.density S.radii) + S.τ * R) / (1 - S.τ) := by
  have h := G.total_loss S hH hC hsmall hrec hp hR hmax
  rw [loss, map_sub, G.ds_one] at h
  apply (G.endpoint p).trans
  apply (le_div_iff₀ (by linarith [S.τ_small])).mpr
  linarith only [h]

/-- The common argument for (17). A nonnegative cost bounded by K ds
loses at most K times the loss of arclength on the retained list.
The discarded factors have product at least one half along the walk. -/
private lemma marked_cost {C H : ℝ} (hH : 0 < H) (hC : 2 * C ≤ H)
    (hsmall : 2 * S.cap * C ≤ S.τ) (hrec : G.RecordEstimate S C H)
    {p : W} (hp : G.Minimizes S p) {d M : ℝ} {m : ℕ}
    (hx : S.Mark (G.src p) d M H m) (hg : S.g = 0)
    (K : ℝ) (hK : 0 ≤ K)
    (hω : ∀ f : C(X, ℝ), (∀ y, dist (G.src p) y ≤ G.len p → 0 ≤ f y) →
      0 ≤ G.ω p f ∧ G.ω p f ≤ K * G.ds p f) :
    G.ω p 1 ≤ 2 * G.ω p S.weight + K * (2 * S.τ * G.len p + S.τ * d) := by
  let D := max (G.len p) d
  let ν := S.density (S.finer D)
  have hlen := G.len_nonneg p
  have hd := hx.positive
  have hD : 0 ≤ D := hlen.trans (le_max_left _ _)
  have hDle : D ≤ G.len p + d := max_le (by linarith) (by linarith)
  have hf : G.ds p (1 - ν) ≤ 2 * S.τ * G.len p + S.τ * d := by
    have h := G.finer_loss S hH hC hsmall hrec hp hD
    change G.ds p (1 - ν) ≤ _ at h
    linarith only [h, mul_le_mul_of_nonneg_left hDle S.τ_nonneg]
  have hlost : G.ω p (1 - ν) ≤ K * G.ds p (1 - ν) := by
    apply (hω _ _).2
    intro y _
    exact sub_nonneg.mpr (S.density_le_one (filter_subset _ _) y)
  have hkeep : 0 ≤ G.ω p ((2 : ℝ) • S.weight - ν) := by
    apply (hω _ _).1
    intro y hy
    exact sub_nonneg.mpr (S.marked_density hx hg (le_max_right _ _)
      (hy.trans (le_max_left _ _)))
  rw [map_sub] at hlost
  rw [map_sub, map_smul, smul_eq_mul] at hkeep
  linarith only [hlost, hkeep, mul_le_mul_of_nonneg_left hf hK]

/-- Symmetric case of (17). The arclength integral equals the shortened
distance when the path minimizes the density-weighted symmetric cost. -/
theorem marked_length {C H : ℝ} (hH : 0 < H) (hC : 2 * C ≤ H)
    (hsmall : 2 * S.cap * C ≤ S.τ) (hrec : G.RecordEstimate S C H)
    {p : W} (hp : G.Minimizes S p) {d M : ℝ} {m : ℕ}
    (hx : S.Mark (G.src p) d M H m) (hg : S.g = 0) (hsym : G.ω p = G.ds p) :
    G.len p ≤ 2 * G.ds p S.weight + 2 * S.τ * G.len p + S.τ * d := by
  have hω : ∀ f : C(X, ℝ), (∀ y, dist (G.src p) y ≤ G.len p → 0 ≤ f y) →
      0 ≤ G.ω p f ∧ G.ω p f ≤ 1 * G.ds p f := by
    intro f hf
    rw [hsym, one_mul]
    have h := G.ds_mono p 0 f hf
    rw [map_zero] at h
    exact ⟨h, le_rfl⟩
  have h := G.marked_cost S hH hC hsmall hrec hp hx hg 1 (by norm_num) hω
  rw [hsym, G.ds_one, one_mul, ← add_assoc] at h
  exact h

/-- Directed case of (17). For ω = ds − dh₀, H is h₀, and the
nonnegative density bound follows from |dh₀| ≤ ds. -/
theorem marked_directed {C H : ℝ} (hH : 0 < H) (hC : 2 * C ≤ H)
    (hsmall : 2 * S.cap * C ≤ S.τ) (hrec : G.RecordEstimate S C H)
    {p : W} (hp : G.Minimizes S p) {d M : ℝ} {m : ℕ}
    (hx : S.Mark (G.src p) d M H m) (hg : S.g = 0)
    (hω : ∀ f : C(X, ℝ), (∀ y, dist (G.src p) y ≤ G.len p → 0 ≤ f y) →
      0 ≤ G.ω p f ∧ G.ω p f ≤ 2 * G.ds p f) :
    G.len p - G.H (G.dst p) + G.H (G.src p) ≤
      2 * G.ω p S.weight + 4 * S.τ * G.len p + 2 * S.τ * d := by
  have h := G.marked_cost S hH hC hsmall hrec hp hx hg 2 (by norm_num) hω
  rw [G.ω_one] at h
  linarith only [h]

#print axioms Scales.marked_density
#print axioms minimizes_subwalk
#print axioms local_distance
#print axioms prefix_loss
#print axioms finer_loss
#print axioms total_loss
#print axioms original_distance
#print axioms marked_length
#print axioms marked_directed

end Walks
end GNRS.Changing
