import Proofs.Combinatorics.GNRSMarkedLaw
import Proofs.Combinatorics.GNRSLocalInput

/-!
# Weighted bits within a sampled cell

Connect the local law of §8 to the marking estimate (20) in §9 of
`Research/GNRSChangingLengths.md`. With the cell weights inserted, a
sample has controlled downward variation on each oriented edge. Its
expected absolute variation is controlled in both directions, and the
lower bound persists if both weights are large.
-/

noncomputable section
namespace GNRS.Trace
open SimpleGraph Problem Assembly Finset Real

variable {V ι : Type*} {G : SimpleGraph V} {T : Set V} {h : V → ℝ}
  {len m : V → V → ℝ} {I : Finset ι} {x y : ι → V} {c E : ℝ} {L : Law V}

/-- Apply the marking procedure to a single cell. The local cut law
itself need not have bounded total weight. -/
theorem LocalLaw.randomize (hL : LocalLaw G T h len m I x y c L)
    (he : 0 < E) (ht : T.Nonempty)
    (diam : ∀ v ∈ T, ∀ w ∈ T, distance G m v w ≤ E)
    (ends : ∀ i ∈ I, x i ∈ T ∧ y i ∈ T) :
    ∃ M : Law V, M.mass = 1 ∧ M.RisesOn G T h ∧
      (∀ v ∈ T, ∀ w ∈ T, M.cost v w ≤ distance G m v w / E) ∧
      ∀ i ∈ I, exp (-2) / 2 * c * distance G len (x i) (y i) / E ≤ M.cost (x i) (y i) := by
  obtain ⟨p, hp⟩ := ht
  obtain ⟨M, hm, hr, hb⟩ :=
    Marking.cell_law L E p hL.1 (fun v hv => (hL.2.1 v hv p hp).trans (diam v hv p hp)) he
  refine ⟨M, hm, hr, ?_, ?_⟩
  · intro v hv w hw
    exact (hb v hv w hw).2.trans (div_le_div_of_nonneg_right (hL.2.1 v hv w hw) he.le)
  · intro i hi
    obtain ⟨hx, hy⟩ := ends i hi
    rw [mul_assoc]
    exact (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hL.2.2 i hi) (by positivity)) he.le).trans
      (hb _ hx _ hy).1

end GNRS.Trace

namespace GNRS.Assembly.Law
open SimpleGraph Finset

variable {V : Type*} (L : Law V) (w : V → ℝ) {v z : V} {E d b : ℝ}

/-- The bit process after multiplying by the weight at the vertex. -/
def weighted (i : L.Ω) (v : V) : ℝ := if L.bit i v then w v else 0

/-- Expected absolute difference under a law of mass one. -/
def variation (v z : V) : ℝ := ∑ i, L.w i * |L.weighted w i v - L.weighted w i z|

/-- A one-sided increment bound holds for each individual row. -/
theorem weighted_step (hd : 0 ≤ d) (hz : 0 ≤ w z) (hw : w v - w z ≤ d)
    (i : L.Ω) (hr : L.bit i v = true → L.bit i z = true) :
    L.weighted w i v - L.weighted w i z ≤ d := by
  unfold weighted
  by_cases hv : L.bit i v = true
  · simpa only [ite_eq_left hv, ite_eq_left (hr hv)] using hw
  · rw [ite_eq_right hv]
    split <;> linarith

/-- In different cells the departure weight alone suffices for the
one-sided bound, even with unrelated choices of bits. -/
theorem weighted_range (i : L.Ω) (hv : 0 ≤ w v) (hw : w v ≤ d) :
    0 ≤ L.weighted w i v ∧ L.weighted w i v ≤ d := by
  unfold weighted
  split
  · exact ⟨hv, hw⟩
  · exact ⟨le_rfl, hv.trans hw⟩

/-- Each differing bit gives a difference at least as large as the
smaller of the two weights. -/
theorem variation_lower (hv : b ≤ w v) (hz : b ≤ w z) :
    b * L.cost v z ≤ L.variation w v z := by
  unfold cost variation weighted
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  cases L.bit i v <;> cases L.bit i z <;> simp
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hz.trans (le_abs_self _)) (L.pos i)
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hv.trans (le_abs_self _)) (L.pos i)
  · exact mul_nonneg (L.pos i) (abs_nonneg _)

/-- Equal bits cost at most the weight difference. Unequal bits can
cost the entire cell scale, with frequency given by the cut distance. -/
theorem variation_upper (hm : L.mass = 1) (he : 0 < E)
    (hv : 0 ≤ w v ∧ w v ≤ E) (hz : 0 ≤ w z ∧ w z ≤ E)
    (hw : |w v - w z| ≤ d) (hc : L.cost v z ≤ d / E) :
    L.variation w v z ≤ 2 * d := by
  have hd := (abs_nonneg _).trans hw
  have h : L.variation w v z ≤ L.mass * d + L.cost v z * E := by
    unfold variation mass cost weighted
    rw [sum_mul, sum_mul, ← sum_add_distrib]
    apply sum_le_sum
    intro i _
    have h₁ := mul_nonneg (L.pos i) hd
    have h₂ := mul_le_mul_of_nonneg_left hv.2 (L.pos i)
    have h₃ := mul_le_mul_of_nonneg_left hz.2 (L.pos i)
    have h₄ := mul_le_mul_of_nonneg_left hw (L.pos i)
    cases L.bit i v <;> cases L.bit i z <;>
      simp [abs_of_nonneg hv.1, abs_of_nonneg hz.1] <;> linarith
  rw [hm] at h
  linarith only [h, (le_div_iff₀ he).mp hc]

#print axioms GNRS.Trace.LocalLaw.randomize
#print axioms weighted_step
#print axioms weighted_range
#print axioms variation_lower
#print axioms variation_upper

end GNRS.Assembly.Law

namespace GNRS.Trace
open SimpleGraph Problem Assembly Finset Real

variable {V ι : Type*} {G : SimpleGraph V} {T : Set V} {h : V → ℝ}
  {len m : V → V → ℝ} {I : Finset ι} {x y : ι → V} {c E : ℝ} {L : Law V}

/-- Simultaneous bounds for the weighted bits within one cell. The last
bound applies at arbitrary positive weight fractions, in particular at
the padding fraction `α / 2`. -/
theorem LocalLaw.weighted (hL : LocalLaw G T h len m I x y c L)
    (he : 0 < E) (ht : T.Nonempty)
    (diam : ∀ v ∈ T, ∀ z ∈ T, distance G m v z ≤ E)
    (ends : ∀ i ∈ I, x i ∈ T ∧ y i ∈ T)
    (w : V → ℝ) (range : ∀ v ∈ T, 0 ≤ w v ∧ w v ≤ E)
    (lip : ∀ v ∈ T, ∀ z ∈ T, |w v - w z| ≤ distance G m v z) :
    ∃ M : Law V, M.mass = 1 ∧
      (∀ v ∈ T, ∀ z ∈ T, G.Adj v z → h v < h z →
        ∀ i, M.weighted w i v - M.weighted w i z ≤ distance G m v z) ∧
      (∀ v ∈ T, ∀ z ∈ T, M.variation w v z ≤ 2 * distance G m v z) ∧
      ∀ i ∈ I, ∀ β : ℝ, 0 ≤ β → β * E ≤ w (x i) → β * E ≤ w (y i) →
        β * (exp (-2) / 2 * c) * distance G len (x i) (y i) ≤ M.variation w (x i) (y i) := by
  obtain ⟨M, hm, hr, hu, hl⟩ := hL.randomize he ht diam ends
  refine ⟨M, hm, ?_, ?_, ?_⟩
  · intro v hv z hz e up i
    have hd := lip v hv z hz
    exact M.weighted_step w ((abs_nonneg _).trans hd) (range z hz).1
      ((le_abs_self _).trans hd) i (hr v hv z hz e up i)
  · intro v hv z hz
    exact M.variation_upper w hm he (range v hv) (range z hz) (lip v hv z hz) (hu v hv z hz)
  · intro i hi β hβ hx hy
    refine le_trans ?_ (M.variation_lower w hx hy)
    have h := mul_le_mul_of_nonneg_left ((div_le_iff₀ he).mp (hl i hi)) hβ
    linarith only [h]

#print axioms LocalLaw.weighted

end GNRS.Trace
