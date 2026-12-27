import Proofs.Combinatorics.GNRSWidthThreshold

/-!
# A finite charge for one active group

A witness consists of an active and an inactive point in reversed
mean order. Both the old row and a paying row of a negative
distance sweep must separate the same two points. We charge the
entire set of such paying rows, independently of how the witness
was chosen. This eliminates any need for measurable tie-breaking.
-/

noncomputable section
open scoped Classical
namespace GNRS.Width
open Assembly Finset

variable {V : Type*} {B A : Set V} {π : V → V} {D : V → V → ℝ}
  {f u : V → ℝ} {p q v w : V} {F : (V → Bool) → ℝ}
  {L N : Law V} {a η : ℝ} {b c : V → Bool}

/-- All inversions of the mean order are small in both sets
of levels. This is the only use of simultaneous selection. -/
def Narrow (B : Set V) (π : V → V) (D : V → V → ℝ) (f u : V → ℝ) (η : ℝ) : Prop :=
  ∀ p ∈ B, ∀ q ∈ B, f p ≤ f q → u q < u p →
    u p - u q ≤ η * D (π p) (π q) ∧ f q - f p ≤ η * D (π p) (π q)

/-- One negative distance sweep with preferred anchor `v`. -/
def tilt (π : V → V) (D : V → V → ℝ) (f : V → ℝ) (a : ℝ) (v p : V) : ℝ :=
  f p - a * D v (π p)

/-- A row contained in the old pattern and covering its active group. -/
def Covers (B : Set V) (π : V → V) (v : V) (b c : V → Bool) : Prop :=
  (∀ p ∈ B, c p = true → b p = true) ∧
    (∀ p ∈ B, π p = v → b p = true → c p = true)

/-- An inversion paid for by the same ordered anchor pair. -/
def Shared (B : Set V) (π : V → V) (f : V → ℝ) (v w : V) (b c : V → Bool) : Prop :=
  ∃ p ∈ B, ∃ q ∈ B, π p = v ∧ π q = w ∧ f p ≤ f q ∧
    b p = true ∧ b q = false ∧ c p = true ∧ c q = false

/-- Headroom for the interval of negative thresholds. Division by
zero gives no charge for a repeated anchor. -/
def rate (a d : ℝ) : ℝ := 2 / (a * d)

/-- The available payment for one group from one anchor pair. -/
def fee (B : Set V) (π : V → V) (D : V → V → ℝ) (f : V → ℝ) (a : ℝ)
    (F : (V → Bool) → ℝ) (N : Law V) (v w : V) (b : V → Bool) : ℝ :=
  rate a (D v w) * N.integral (fun c => if Shared B π f v w b c then F c else 0)

theorem fee_nonneg (h : Residual B f F) (ha : 0 < a) (hd : 0 ≤ D v w)
    (π : V → V) (N : Law V) (b : V → Bool) : 0 ≤ fee B π D f a F N v w b := by
  apply mul_nonneg (by unfold rate; positivity)
  apply sum_nonneg
  intro i _
  apply mul_nonneg (N.pos i)
  dsimp only
  split
  · exact h.nn _
  · exact le_rfl

/-- An event of sufficient width yields a single covering pattern
at cost bounded by the available fee. -/
theorem payment (h : Residual B f F) (ha : 0 < a) (hd : 0 < D v w)
    {E : (V → Bool) → Prop} (wide : a * D v w / 2 ≤ amount N E)
    (good : ∀ i, 0 < N.w i → E (N.bit i) → Shared B π f v w b (N.bit i) ∧
      ∃ c, Covers B π v b c ∧ F c ≤ F (N.bit i)) :
    ∃ c, F c ≤ fee B π D f a F N v w b ∧ Covers B π v b c := by
  let S := {i : N.Ω | 0 < N.w i ∧ E (N.bit i)}
  have live : S.Nonempty := by
    by_contra empty
    have zero : amount N E ≤ 0 := by
      apply sum_nonpos
      intro i _
      split
      · rename_i hit
        exact le_of_not_gt fun pos => empty ⟨i, pos, hit⟩
      · exact le_rfl
    exact (not_lt_of_ge (wide.trans zero) (by positivity)).elim
  obtain ⟨j, ⟨pos, hit⟩, low⟩ :=
    Set.exists_min_image S (fun i => F (N.bit i)) (Set.toFinite _) live
  obtain ⟨c, cover, cheaper⟩ := (good j pos hit).2
  refine ⟨c, cheaper.trans ?_, cover⟩
  have lower : amount N E * F (N.bit j) ≤
      N.integral (fun c => if Shared B π f v w b c then F c else 0) := by
    rw [amount, sum_mul]
    apply sum_le_sum
    intro i _
    dsimp only
    rcases (N.pos i).eq_or_lt with e | hi
    · simp [← e]
    by_cases ei : E (N.bit i)
    · rw [ite_eq_left ei, ite_eq_left (good i hi ei).1]
      exact mul_le_mul_of_nonneg_left (low i ⟨hi, ei⟩) hi.le
    · rw [ite_eq_right ei, zero_mul]
      apply mul_nonneg hi.le
      split
      · exact h.nn _
      · exact le_rfl
  have hrate : 0 < rate a (D v w) := by unfold rate; positivity
  have cancel : rate a (D v w) * (a * D v w / 2) = 1 := by
    unfold rate
    field_simp
  unfold fee
  apply le_trans _ (mul_le_mul_of_nonneg_left lower hrate.le)
  rw [← mul_assoc]
  exact le_mul_of_one_le_left (h.nn _) (cancel.symm.trans_le
    (mul_le_mul_of_nonneg_left wide hrate.le))

#print axioms Narrow
#print axioms tilt
#print axioms Covers
#print axioms Shared
#print axioms fee_nonneg
#print axioms payment

end GNRS.Width
