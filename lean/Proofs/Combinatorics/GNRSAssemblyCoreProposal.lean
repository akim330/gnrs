import Proofs.Combinatorics.GNRSAssemblyCoreTable
import Proofs.Combinatorics.GNRSAssemblyCoreCompare

/-!
# The random proposal at a piece

Section 7 of `Papers/gnrs-article.tex` keeps the sweeps outside the chosen
block. Inside, it uses a single fresh sweep and fills all the other slots
with the mean sweep. The trace of every proposal is exactly the incoming
table trace on the input. The averaged proposal has the prescribed
one-masses, but its different realizations retain individual fluctuations.
-/

noncomputable section
namespace GNRS.Assembly.Core
open Finset
open scoped Classical

variable {V W : Type*} {k : ℕ} {X Q : Set V} {α η : ℝ}

/-- Fix a sweep whenever possible. All uses with an actual law have
the cutoff bound checked in `sweep_spec`. -/
def sweep (M : ℝ) (u : V → ℝ) : Law V :=
  if h : ∃ L : Law V, L.Sweep M u then h.choose else Law.blank 0 le_rfl

lemma sweep_spec [Fintype V] {M : ℝ} {u : V → ℝ} (hM : 0 ≤ M) (hu : ∀ x, |u x| ≤ M) :
    (sweep M u).Sweep M u := by
  have ex := Law.exists_sweep u hM (fun x => abs_le.mp (hu x))
  rw [sweep, dite_eq_left ex]
  exact ex.choose_spec

/-- The one-mass and disagreement tests are used both before and after
averaging. Keeping them as test functions avoids repeating the algebra
of mixtures for each observable. -/
def onBit (x : V) (a : V → Bool) : ℝ := if a x then 1 else 0

def onGap (x y : V) (a : V → Bool) : ℝ := if a x = a y then 0 else 1

lemma bit_eq (L : Law V) (x : V) : L.integral (onBit x) = L.oneMass x := by
  simp [Law.integral, Law.oneMass, onBit, mul_ite]

lemma gap_eq (L : Law V) (x y : V) : L.integral (onGap x y) = L.cost x y := by
  simp [Law.integral, Law.cost, onGap, mul_ite]

private lemma plus_eq (L N : Law V) (F : (V → Bool) → ℝ) :
    (L.plus N).integral F = L.integral F + N.integral F := by
  unfold Law.integral Law.plus
  erw [Fintype.sum_sum_type]
  rfl

private lemma scale_eq (L : Law V) (r : ℝ) (hr : 0 ≤ r) (F : (V → Bool) → ℝ) :
    (L.scale r hr).integral F = r * L.integral F := by
  simp only [Law.integral, Law.scale, mul_assoc, mul_sum]
  rfl

variable [PseudoMetricSpace V] {S : Setup V k}

/-- Unnormalized integral over the original table of perturbations. -/
def table (S : Setup V k) (F : Fin (size k) → V → ℝ) (H : (V → Bool) → ℝ) : ℝ :=
  ∑ i, (sweep S.M (S.h + F i)).integral H

namespace Block
variable (B : Block S X)

/-- Preserve each sweep outside the selected block, with weight one. -/
def outside : Law V :=
  Sampling.mixture (fun _ : ↥(univ \ B.U) => 1) (fun _ => zero_le_one)
    (fun _ => id) (fun i => sweep S.M (S.h + B.F i.val))

/-- Put an arbitrary law in one selected slot and use copies of the
mean sweep in all the other selected slots. Normalize only at the end. -/
def insertLaw (L : Law V) : Law V :=
  (B.outside.plus (L.padMean (sweep S.M B.u) k)).scale (1 / size k) (by positivity)

/-- The fresh sweeps alone form a law with the flatness bound on edges. -/
def fresh (Y : Draw V) : Law V :=
  Sampling.mixture Y.w Y.pos (fun _ => id) (fun i => sweep S.M (B.u + Y.f i))

/-- Each proposal has one random scalar sweep. This choice is observed
before lifting under submodular order. -/
def proposal (Y : Draw V) : Proposal V where
  Ω := Y.Ω
  finite := Y.finite
  w := Y.w
  pos := Y.pos
  total := Y.total
  law i := B.insertLaw (sweep S.M (B.u + Y.f i))

lemma outside_eq (H : (V → Bool) → ℝ) :
    B.outside.integral H =
      ∑ i ∈ univ \ B.U, (sweep S.M (S.h + B.F i)).integral H := by
  rw [outside, Law.integral_mixture]
  simp only [one_mul]
  exact sum_coe_sort _ (fun i => (sweep S.M (S.h + B.F i)).integral H)

lemma insert_eq (L : Law V) (H : (V → Bool) → ℝ) :
    (size k : ℝ) * (B.insertLaw L).integral H =
      B.outside.integral H + (L.padMean (sweep S.M B.u) k).integral H := by
  have h : (size k : ℝ) ≠ 0 := (Nat.cast_pos.mpr (size_pos k)).ne'
  rw [insertLaw, scale_eq, plus_eq, ← mul_assoc, mul_one_div, div_self h, one_mul]

lemma insert_expanded (L : Law V) (H : (V → Bool) → ℝ) :
    (size k : ℝ) * (B.insertLaw L).integral H =
      B.outside.integral H +
      (L.integral H + (B.U.card - 1 : ℝ) * (sweep S.M B.u).integral H) := by
  rw [B.insert_eq, Law.padMean_integral, B.card, Nat.cast_mul, Nat.cast_ofNat]

/-- Integrating under the averaged proposal gives precisely the same
expression with the fresh law in place of the individual sweep. -/
lemma average_eq (Y : Draw V) (H : (V → Bool) → ℝ) :
    (B.proposal Y).average.integral H = (B.insertLaw (B.fresh Y)).integral H := by
  apply mul_left_cancel₀ (by exact_mod_cast (size_pos k).ne' : (size k : ℝ) ≠ 0)
  rw [Proposal.average, Law.integral_mixture, B.insert_expanded, fresh, Law.integral_mixture]
  change (size k : ℝ) * (∑ i, Y.w i * (B.insertLaw (sweep S.M (B.u + Y.f i))).integral H) = _
  rw [mul_sum]
  simp only [mul_left_comm (size k : ℝ) (Y.w _), B.insert_expanded]
  simp only [mul_add, sum_add_distrib, ← sum_mul, Y.total, one_mul]

variable [Fintype V]

lemma mean_sweep : (sweep S.M B.u).Sweep S.M B.u :=
  sweep_spec S.cutoff_nonneg (fun x => by linarith only [B.room x,S.dpos])

/-- Every outcome fits in the common interval, including those of
zero probability. -/
lemma new_sweep {z : V → ℝ} (hz : ∀ x, |z x| ≤ S.D) :
    (sweep S.M (B.u + z)).Sweep S.M (B.u + z) :=
  sweep_spec S.cutoff_nonneg fun x =>
    (abs_add_le _ _).trans ((add_le_add le_rfl (hz x)).trans (B.room x))

/-- Every proposal agrees with the input table on every test read
from the adhesion, with the same normalization. -/
lemma incoming {z : V → ℝ} (hz : ∀ x, |z x| ≤ S.D) (zero : ∀ x ∈ X, z x = 0)
    {H : (V → Bool) → ℝ} (read : Law.Reads X H) :
    (size k : ℝ) * (B.insertLaw (sweep S.M (B.u + z))).integral H = table S B.F H := by
  have replace (v : V → ℝ) (hv : (sweep S.M v).Sweep S.M v)
      (same : ∀ x ∈ X, v x = B.u x) :
      (∑ i ∈ B.U, (sweep S.M (S.h + B.F i)).integral H) =
        B.U.card * (sweep S.M v).integral H :=
    Law.average_trace B.U (fun i => S.h + B.F i) v B.order
      (fun x hx => by rw [same x hx]; exact B.mean x) _ _
      (fun i _ => sweep_spec S.cutoff_nonneg (B.hist.room i)) hv H read
  have base := replace _ B.mean_sweep (fun _ _ => rfl)
  have same := replace _ (B.new_sweep hz) (fun x hx => by simp [zero x hx])
  have eq := mul_left_cancel₀ B.card_pos.ne' (same.symm.trans base)
  rw [B.insert_expanded, B.outside_eq, eq, table,
    ← sum_sdiff (subset_univ B.U) (f := fun i => (sweep S.M (S.h + B.F i)).integral H), base]
  ring

/-- The increment of the one-mass in a realized proposal comes only
from the freshly drawn slot. This form also evaluates the average. -/
lemma insert_height (L : Law V) (x : V) :
    (size k : ℝ) * (B.insertLaw L).oneMass x =
      size k * (S.M + S.h x) + (L.oneMass x - (S.M + B.u x)) := by
  have affine := B.affine (S.M + S.h x) 1 (B.hist.zero x) (B.sum x)
  have old (i : Fin (size k)) :
      (sweep S.M (S.h + B.F i)).oneMass x = S.M + S.h x + B.F i x := by
    rw [(sweep_spec S.cutoff_nonneg (B.hist.room i)).oneMass, Pi.add_apply, add_assoc]
  rw [← bit_eq, B.insert_expanded, B.outside_eq]
  simp only [bit_eq, old, B.mean_sweep.oneMass]
  simp only [u,Pi.add_apply]
  simp only [one_mul] at affine
  linarith only [affine]

lemma fresh_mass {Y : Draw V} (bound : ∀ i x, |Y.f i x| ≤ S.D) :
    (B.fresh Y).mass = S.M + S.M := by
  have mass (L : Law V) : L.mass = L.integral (fun _ => 1) := by
    simp [Law.mass, Law.integral]
  rw [mass, fresh, Law.integral_mixture]
  simp only [← mass, fun i => (B.new_sweep (bound i)).mass, ← sum_mul, Y.total, one_mul]

lemma fresh_height {Y : Draw V} (bound : ∀ i x, |Y.f i x| ≤ S.D)
    (center : ∀ x, Y.mean x = 0) (x : V) :
    (B.fresh Y).oneMass x = S.M + B.u x := by
  rw [← bit_eq, fresh, Law.integral_mixture]
  have zero := center x
  unfold Draw.mean at zero
  simp only [bit_eq, fun i => (B.new_sweep (bound i)).oneMass, Pi.add_apply,
    mul_add, sum_add_distrib, ← sum_mul, Y.total, one_mul, zero, add_zero]

lemma fresh_cost {Y : Draw V} (bound : ∀ i x, |Y.f i x| ≤ S.D) (x y : V) :
    (B.fresh Y).cost x y =
      ∑ i, Y.w i * |(B.u x + Y.f i x) - (B.u y + Y.f i y)| := by
  rw [fresh, Sampling.cost_mixture]
  exact sum_congr rfl fun i _ => congrArg (Y.w i * ·) ((B.new_sweep (bound i)).cost x y)

/-- The height specification is exact on the whole vertex set. -/
lemma average_height {Y : Draw V} (bound : ∀ i x, |Y.f i x| ≤ S.D)
    (center : ∀ x, Y.mean x = 0) (x : V) :
    (B.proposal Y).average.oneMass x = S.M + S.h x := by
  rw [← bit_eq, B.average_eq, bit_eq]
  apply mul_left_cancel₀ (by exact_mod_cast (size_pos k).ne' : (size k : ℝ) ≠ 0)
  rw [B.insert_height, B.fresh_height bound center, sub_self, add_zero]

/-- Scaling the one-mass difference before averaging exhibits the
centered perturbation in the single fresh slot exactly once. -/
lemma sample_gap {Y : Draw V} (bound : ∀ i x, |Y.f i x| ≤ S.D)
    (x y : V) (i : Y.Ω) :
    (size k : ℝ) * (((B.proposal Y).law i).oneMass x - ((B.proposal Y).law i).oneMass y) =
      size k * (S.h x - S.h y) + (Y.f i x - Y.f i y) := by
  change (size k : ℝ) * ((B.insertLaw (sweep S.M (B.u + Y.f i))).oneMass x -
    (B.insertLaw (sweep S.M (B.u + Y.f i))).oneMass y) = _
  rw [mul_sub, B.insert_height, B.insert_height,
    (B.new_sweep (bound i)).oneMass, (B.new_sweep (bound i)).oneMass, Pi.add_apply, Pi.add_apply]
  ring

end Block

omit [PseudoMetricSpace V] in
/-- A centered real increment retains at least half its absolute
expectation after adding any deterministic displacement. -/
lemma centered_variation (Y : Draw V) (center : ∀ x, Y.mean x = 0) (x y : V) (t : ℝ) :
    Y.variation x y ≤ 2 * Y.spread x y t := by
  have first : |t| ≤ Y.spread x y t := by
    unfold Draw.mean at center
    have avg : ∑ i, Y.w i * (t + (Y.f i x - Y.f i y)) = t := by
      simp only [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib,
        ← sum_mul, Y.total, one_mul, center, sub_zero, add_zero]
    calc
      _ = |∑ i, Y.w i * (t + (Y.f i x - Y.f i y))| := congrArg abs avg.symm
      _ ≤ _ := (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun i _ => by
        rw [abs_mul, abs_of_nonneg (Y.pos i)])
  rw [Y.variation_eq, two_mul]
  refine le_trans ?_ (add_le_add le_rfl first)
  calc
    _ ≤ ∑ i, Y.w i * (|t + (Y.f i x - Y.f i y)| + |t|) := by
      refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (Y.pos i)
      simpa only [add_sub_cancel_left] using abs_sub (t + (Y.f i x - Y.f i y)) t
    _ = _ := by simp only [Draw.spread,mul_add,sum_add_distrib,← sum_mul,Y.total,one_mul]

/-- The variation bound of the input scalar is inherited by the
pre-lift one-mass fluctuations, with a factor fixed before the tree. -/
theorem Block.fluctuation [Fintype V] (B : Block S X)
    {H : SimpleGraph W} {f : W → V} {Y : Draw V}
    (scalar : Scalar H f Q B.u S.D (delta k) α η Y) (x y : W)
    (pos : 0 < dist (f x) (f y))
    (short : dist (f x) (f y) ≤ α/576 * Metric.infDist (f y) Q) :
    factor k η * dist (f x) (f y) ≤ (B.proposal Y).fluctuation (f x) (f y) := by
  let t := (size k : ℝ) * (S.h (f x) - S.h (f y))
  have spread : Y.spread (f x) (f y) t =
      size k * (B.proposal Y).fluctuation (f x) (f y) := by
    rw [Proposal.fluctuation, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_left_comm, ← abs_of_pos (by exact_mod_cast size_pos k : (0:ℝ) < size k),
      ← abs_mul, B.sample_gap scalar.bound]
    rfl
  rw [factor, div_mul_eq_mul_div]
  apply (div_le_iff₀ (mul_pos (by norm_num) (Nat.cast_pos.mpr (size_pos k)))).mpr
  apply (scalar.gain x y pos short).trans
  apply (centered_variation Y scalar.centered (f x) (f y) t).trans
  rw [spread]
  exact le_of_eq (by ring)

/-- A common affine majorant for the slot costs on one edge. For steep
height differences every slot increment keeps the same sign, so take
the signed increment itself. For flatter heights the constant bound by
the edge length suffices. -/
private lemma edge_majorant (k : ℕ) {t d : ℝ} (ht : |t| ≤ d) :
    ∃ b c : ℝ, b ≤ d ∧ ∀ z, |z| ≤ d/16 →
      max |t + z| (2 * delta k * d) ≤ b + c * z := by
  have hd := (abs_nonneg _).trans ht
  have scale := mul_le_mul_of_nonneg_right (delta_le k) hd
  obtain ⟨lo,hi⟩ := abs_le.mp ht
  rcases le_or_gt (d/2) t with steep | flat
  · refine ⟨t,1,hi,fun z hz => ?_⟩
    obtain ⟨a,b⟩ := abs_le.mp hz
    rw [max_le_iff, abs_le]
    constructor
    · constructor <;> linarith only [a,steep,hd]
    · linarith only [scale,a,steep,hd]
  rcases le_or_gt t (-(d/2)) with steep | flat'
  · refine ⟨-t,-1,by linarith only [lo],fun z hz => ?_⟩
    obtain ⟨a,b⟩ := abs_le.mp hz
    rw [max_le_iff, abs_le]
    constructor
    · constructor <;> linarith only [b,steep,hd]
    · linarith only [scale,b,steep,hd]
  refine ⟨d,0,le_rfl,fun z hz => ?_⟩
  obtain ⟨a,b⟩ := abs_le.mp hz
  rw [max_le_iff, abs_le]
  constructor
  · constructor <;> linarith only [a,b,flat,flat',hd]
  · linarith only [scale,hd]

/-- The total affine contribution has zero perturbation term. This
gives upper constant one on every edge where the fresh law is flat,
including a restored joining edge. -/
theorem Block.upper [Fintype V] (B : Block S X) (Y : Draw V) (x y : V)
    (flat : (B.fresh Y).cost x y ≤ max |B.u x - B.u y| (2 * delta k * dist x y)) :
    (B.proposal Y).average.cost x y ≤ dist x y := by
  let g (i : Fin (size k)) := B.F i x - B.F i y
  let z := B.m x - B.m y
  have total : ∑ i, g i = 0 := by simp only [g, sum_sub_distrib, B.hist.zero, sub_zero]
  have selected : ∑ i ∈ B.U, g i = B.U.card * z := by
    simp only [g,z,sum_sub_distrib,B.sum,mul_sub]
  obtain ⟨b,c,base,control⟩ := edge_majorant k (S.lip x y)
  have old : B.outside.integral (onGap x y) ≤
      ∑ i ∈ univ \ B.U, (b + c * g i) := by
    rw [B.outside_eq]
    apply sum_le_sum
    intro i _
    rw [gap_eq, (sweep_spec S.cutoff_nonneg (B.hist.room i)).cost,
      Pi.add_apply, Pi.add_apply, add_sub_add_comm]
    exact (le_max_left ..).trans (control _ (B.hist.increment i x y))
  have picked : max |B.u x - B.u y| (2 * delta k * dist x y) ≤ b + c * z := by
    rw [Block.u, Pi.add_apply, Pi.add_apply, add_sub_add_comm]
    exact control _ (B.increment x y)
  have copies : 0 ≤ (B.U.card : ℝ) - 1 :=
    sub_nonneg.mpr (by exact_mod_cast (show 0 < B.U.card by rw [B.card]; positivity))
  have fixed := mul_le_mul_of_nonneg_left ((le_max_left ..).trans picked) copies
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (size_pos k) : 0 < (size k : ℝ))
  rw [← gap_eq, B.average_eq, B.insert_expanded, gap_eq (B.fresh Y),
    gap_eq (sweep S.M B.u), B.mean_sweep.cost]
  have sum := B.affine b c total selected
  have upper := mul_le_mul_of_nonneg_left base (Nat.cast_nonneg (size k))
  linarith only [old,flat.trans picked,fixed,sum,upper]

#print axioms sweep_spec
#print axioms bit_eq
#print axioms gap_eq
#print axioms Block.outside_eq
#print axioms Block.insert_eq
#print axioms Block.insert_expanded
#print axioms Block.average_eq
#print axioms Block.mean_sweep
#print axioms Block.new_sweep
#print axioms Block.incoming
#print axioms Block.insert_height
#print axioms Block.fresh_mass
#print axioms Block.fresh_height
#print axioms Block.fresh_cost
#print axioms Block.average_height
#print axioms Block.sample_gap
#print axioms centered_variation
#print axioms Block.fluctuation
#print axioms Block.upper

end GNRS.Assembly.Core
