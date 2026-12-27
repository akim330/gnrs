import Proofs.Combinatorics.GNRSAssemblyScheduleMargin
import Proofs.Combinatorics.GNRSAssemblyTests
import Proofs.Combinatorics.GNRSAssemblyUniform

/-!
# Uniform parameters for the separator construction

Use one additional pair for the proposal under consideration, as in
§8 of `Papers/gnrs-article.tex`. The only free numerical inputs are the
station size and the padding constants. Capping the padding probability
at one permits choosing `Rates` even before there is a host on which to
test the probability hypothesis.
-/

noncomputable section
namespace GNRS.Assembly.Schedule

/-- All numerical parameters are fixed without the graph. `L` normalizes
the three-Lipschitz noise and `K` sets the two protection thresholds. -/
structure Parameters (k : ℕ) (α π : ℝ) where
  hk : 0 < k
  ha : 0 < α
  small : α ≤ 1/8
  hp : 0 < π
  m : ℕ
  many : 2 * capacity k + (Nat.factorial k)^2 < m
  L : ℝ
  one : 1 ≤ L
  scale : ((m : ℝ) - 1) * (3 / L) ≤ 1
  K : ℝ
  parameter : K = 1 + 2 / (weight m L / (16 * k))
  η : ℝ
  radius : η = 1 / (2 * (200*K))

namespace Parameters
variable {k : ℕ} {α π : ℝ} (B : Parameters k α π)

/-- The prescribed slot count and list factor always suffice. -/
def choose (hk : 0 < k) (ha : 0 < α) (small : α ≤ 1/8) (hp : 0 < π) :
    Parameters k α π := by
  let m := 2 * (capacity k + 1) + (Nat.factorial k)^2 + 2
  let L := 3 * ((m : ℝ) - 1)
  let K := 1 + 2 / (weight m L / (16 * k))
  have count : (2:ℝ) ≤ m := by exact_mod_cast (show 2 ≤ m by unfold m; omega)
  have one : 1 ≤ L := by unfold L; linarith only [count]
  refine ⟨hk,ha,small,hp,m,by unfold m; omega,L,one,?_,K,rfl,1 / (2 * (200*K)),rfl⟩
  rw [← mul_div_assoc]
  exact (div_le_iff₀ (zero_lt_one.trans_le one)).mpr (by unfold L; linarith)

lemma count : 0 < B.m := lt_of_le_of_lt (Nat.zero_le _) B.many

lemma list_pos : 0 < B.L := zero_lt_one.trans_le B.one

lemma launch_pos : 0 < weight B.m B.L / (16 * k) := by
  have hm := B.count
  have hk := B.hk
  have hl := B.list_pos
  unfold weight
  positivity

lemma threshold : 1 ≤ B.K := by
  rw [B.parameter]
  exact le_add_of_nonneg_right (div_nonneg (by norm_num) B.launch_pos.le)

lemma eta_pos : 0 < B.η := by
  have := zero_lt_one.trans_le B.threshold
  rw [B.radius]
  positivity

lemma eta_le : B.η ≤ 1 := by
  have := zero_lt_one.trans_le B.threshold
  rw [B.radius]
  exact (div_le_iff₀ (by positivity)).mpr (by linarith only [B.threshold])

lemma slope_pos : 0 < gapSlope k α B.η := by
  have := B.eta_pos
  have hk := B.hk
  have ha := B.ha
  unfold gapSlope
  positivity

lemma slope_le : gapSlope k α B.η ≤ 1 := by
  have k1 : 1 ≤ (k : ℝ) := by exact_mod_cast B.hk
  have bound := (mul_le_of_le_one_right B.ha.le B.eta_le).trans B.small
  apply (div_le_iff₀ (by positivity : 0 < 8 * (k : ℝ))).mpr
  linarith only [k1,bound]

lemma gap_ge : 1 ≤ 6 / (weight B.m B.L * min π 1 * gapSlope k α B.η) := by
  have hm : 1 ≤ (B.m : ℝ) := by exact_mod_cast B.count
  have hl := B.one
  have p := lt_min B.hp zero_lt_one
  have w : 0 < weight B.m B.L := by unfold weight; positivity
  have w1 : weight B.m B.L ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * (B.m : ℝ) * B.L)).mpr
    linarith only [one_le_mul_of_one_le_of_one_le hm hl]
  have bound := (mul_le_of_le_one_right (mul_pos w p).le B.slope_le).trans
    ((mul_le_of_le_one_right w.le (min_le_right ..)).trans w1)
  exact (le_div_iff₀ (mul_pos (mul_pos w p) B.slope_pos)).mpr (by linarith only [bound])

/-- Both estimates fit below one diameter, so a single cutoff margin
works for all tests in the same law. -/
lemma launch_margin {d Δ : ℝ} (nonneg : 0 ≤ d) (le : d ≤ Δ) :
    d / (8 * k * B.L) ≤ Δ := by
  have k1 : 1 ≤ (k : ℝ) := by exact_mod_cast B.hk
  have den := one_le_mul_of_one_le_of_one_le
    (show 1 ≤ 8 * (k : ℝ) by linarith only [k1]) B.one
  exact (div_le_self nonneg den).trans le

lemma gap_margin {d Δ : ℝ} (nonneg : 0 ≤ d) (le : d ≤ Δ) :
    gapSlope k α B.η * d / B.L ≤ Δ :=
  (div_le_self (mul_nonneg B.slope_pos.le nonneg) B.one).trans
    ((mul_le_of_le_one_left nonneg B.slope_le).trans le)

/-- The exact rates of the two averaged retirement tests. -/
def rates : Rates where
  b₀ := weight B.m B.L / (16 * k)
  gap := 6 / (weight B.m B.L * min π 1 * gapSlope k α B.η)
  launch_pos := B.launch_pos
  gap_ge := B.gap_ge

#print axioms choose
#print axioms count
#print axioms list_pos
#print axioms launch_pos
#print axioms threshold
#print axioms eta_pos
#print axioms eta_le
#print axioms slope_pos
#print axioms slope_le
#print axioms gap_ge
#print axioms launch_margin
#print axioms gap_margin
#print axioms rates
end Parameters
end GNRS.Assembly.Schedule
