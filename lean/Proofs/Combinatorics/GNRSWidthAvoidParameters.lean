import Proofs.Combinatorics.GNRSWidthAvoidGrid

/-!
# A single grid for all stations

Explicit arithmetic choice in `lem:avoid` of `Papers/gnrs-article.tex`.
For a large integer `T` use tolerance `1/T²`, at most `3T+1` scales
per anchor and at least `T²` grid points. The inequality `T ≤ 2^T`
then suffices to cover both the moving and stationary scale ranges.
-/

noncomputable section
open scoped Classical
namespace GNRS.Width.Avoid
open Finset

/-- The scale exponent and mesh threshold depend only on the parameters
of the estimate. `Q` bounds the range in units of the test length. -/
structure Parameters (k m : ℕ) (c Q ε : ℝ) where
  hc : 0 < c
  δ : ℝ
  positive : 0 < δ
  small : δ ≤ 1
  d : ℕ
  fixed : 6 + 6*(Q+2)/δ ≤ 2^d
  moving : 30/δ ≤ 2^d
  n₀ : ℕ
  bound : ∀ n : ℕ, n₀ ≤ n →
    ((1 + k*(1 + m*(d+1)) : ℕ):ℝ) * (4*δ/c + 1/(n+2)) ≤ ε

variable {k m n : ℕ} {c Q ε l : ℝ}

/-- Existence of uniform tolerances, independent of the station and its
number of scales. -/
theorem parameters (k m : ℕ) (hc : 0 < c) (hQ : 0 ≤ Q) (he : 0 < ε) :
    Nonempty (Parameters k m c Q ε) := by
  let C := ((1 + k*(1 + 4*m) : ℕ):ℝ)
  obtain ⟨T,hT⟩ := exists_nat_ge (max (30+6*(Q+2)) (C*(4/c+1)/ε))
  have big := (max_le_iff.mp hT).1
  have one : 1 ≤ (T:ℝ) := by linarith only [big,hQ]
  have one' : 1 ≤ T := by exact_mod_cast one
  have pos : 0 < (T:ℝ) := by linarith only [one]
  have sq : 1 ≤ (T:ℝ)^2 := one_le_pow₀ one
  have pow : (T:ℝ)^2*T ≤ 2^(3*T) := by
    rw [mul_comm 3, pow_mul]
    have lt : (T:ℝ) ≤ 2^T := by exact_mod_cast T.lt_two_pow_self.le
    simpa only [show 3 = 2 + 1 from rfl, pow_succ _ 2] using
      pow_le_pow_left₀ pos.le lt 3
  have large := mul_le_mul_of_nonneg_left big (sq_nonneg (T:ℝ))
  refine ⟨⟨hc, 1/(T:ℝ)^2, by positivity, one_div_le_one_div_of_le
    (by norm_num : (0:ℝ) < 1) sq |>.trans_eq (by norm_num), 3*T, ?_, ?_, T^2, ?_⟩⟩
  · rw [div_div_eq_mul_div, div_one]
    linarith only [pow, large, sq]
  · rw [div_div_eq_mul_div, div_one]
    linarith only [pow, large, mul_nonneg (sq_nonneg (T:ℝ)) hQ, sq]
  intro n hn
  have fine : (T:ℝ)^2 ≤ n + 2 :=
    (show (T:ℝ)^2 ≤ n by exact_mod_cast hn).trans (by linarith)
  have single : 4*(1/(T:ℝ)^2)/c + 1/(n+2) ≤ (4/c+1)/(T:ℝ)^2 := by
    calc
      _ ≤ 4*(1/(T:ℝ)^2)/c + 1/(T:ℝ)^2 :=
        add_le_add_right (one_div_le_one_div_of_le (by positivity) fine) _
      _ = _ := by ring
  have size : ((1 + k*(1 + m*(3*T + 1)) : ℕ):ℝ) ≤ C*T := by
    unfold C
    have h : 1 + k*(1 + m*(3*T + 1)) ≤ (1 + k*(1 + 4*m))*T := by
      calc
        _ ≤ T + k*(T + m*(4*T)) := Nat.add_le_add one'
          (Nat.mul_le_mul_left k (Nat.add_le_add one' (Nat.mul_le_mul_left m (by omega))))
        _ = _ := by ring
    exact_mod_cast h
  refine (mul_le_mul size single (by positivity) (by unfold C; positivity)).trans ?_
  rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < (T:ℝ)^2)]
  have budget := (div_le_iff₀ he).mp (max_le_iff.mp hT).2
  linarith only [mul_le_mul_of_nonneg_right budget pos.le]

/-- Use any smaller list of tests on this grid, including lists which
depend on all the previously chosen perturbations. -/
theorem Parameters.avoid (P : Parameters k m c Q ε) (hn : P.n₀ ≤ n) (hl : 0 < l)
    {I : Type*} (s : Finset I) (size : s.card ≤ 1 + k*(1 + m*(P.d+1)))
    (F : I → ℝ → ℝ) (expand : ∀ i ∈ s, Stretch c l (F i))
    (good : ℝ → Prop)
    (cover : ∀ u ∈ Set.Icc (0:ℝ) 1, (∀ i ∈ s, 2*P.δ*l ≤ |F i u|) → good u) :
    1 - ε ≤ (grid n).E (fun u => if good u then 1 else 0) := by
  have hc := P.hc
  have hδ := P.positive
  have cost := (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr size : (s.card:ℝ) ≤ _) (by positivity : 0 ≤ 4*P.δ/c + 1/((n:ℝ)+2))).trans
    (P.bound n hn)
  exact (sub_le_sub_left cost 1).trans (many n s hδ hc hl F expand good cover)

#print axioms parameters
#print axioms Parameters.avoid

end GNRS.Width.Avoid
