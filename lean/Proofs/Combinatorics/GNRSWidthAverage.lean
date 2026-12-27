import Proofs.Combinatorics.GNRSWidthCrossing
import Proofs.Combinatorics.GNRSWidthRestriction

/-!
# The final law of a random assignment

Average first over the samples and then over the slots. The
conditional estimates for unnormalized total column integrals
become cost lower bounds divided by the number of slots. The
marginal and implication invariants suffice for all upper and
order requirements on the true graph.
-/

noncomputable section
open scoped Classical
namespace GNRS.Width
open Assembly Finset

variable {V : Type*} {I : Type} {i j : I} {s : Finset I} {X Y : Set V}
  {P : Trial (I → Law V)} {A B C : I → Law V} {m g : ℝ} {x y : V}

namespace Trial

/-- Average a finite family of cut laws with possibly different
sample spaces. -/
def average {α : Type*} (T : Trial α) (F : α → Law V) : Law V :=
  Sampling.mixture T.w (fun j => (T.pos j).le) (fun _ => id) (fun j => F (T.val j))

theorem average_integral {α : Type*} (T : Trial α) (F : α → Law V) (u : (V → Bool) → ℝ) :
    (T.average F).integral u = T.E (fun a => (F a).integral u) :=
  Law.integral_mixture _ _ _ _

theorem average_one {α : Type*} (T : Trial α) (F : α → Law V) (x : V) :
    (T.average F).oneMass x = T.E (fun a => (F a).oneMass x) := by
  simpa [Law.integral, Law.oneMass, mul_ite] using
    T.average_integral F (fun b => if b x then 1 else 0)

theorem average_cost {α : Type*} (T : Trial α) (F : α → Law V) (x y : V) :
    (T.average F).cost x y = T.E (fun a => (F a).cost x y) :=
  Sampling.cost_mixture _ _ _ _ _ _

theorem average_rising {α : Type*} {T : Trial α} {F : α → Law V}
    (rise : T.All fun a => Rising (F a) x y) : Rising (T.average F) x y := by
  rintro ⟨i, j⟩ pos
  change 0 < T.w i * (F (T.val i)).w j at pos
  exact rise i j (pos_of_mul_pos_right pos (T.pos i).le)

variable [Fintype I]

/-- Pool each realized assignment and normalize by the slot count. -/
def law (P : Trial (I → Law V)) : Law V :=
  (P.average (pool univ)).scale (Fintype.card I : ℝ)⁻¹ (by positivity)

theorem law_one (P : Trial (I → Law V)) (x : V) :
    P.law.oneMass x = (Fintype.card I : ℝ)⁻¹ * P.E (fun B => Width.total B x) := by
  rw [law, Law.scale_oneMass, average_one]
  simp only [pool_oneMass, Width.total]

theorem law_rising (rise : ∀ i, P.All fun B => Rising (B i) x y) : Rising P.law x y := by
  have pooled : Rising (P.average (pool univ)) x y :=
    average_rising fun j => pool_rising.mpr fun i _ => rise i j
  intro j pos
  change 0 < (Fintype.card I : ℝ)⁻¹ * (P.average (pool univ)).w j at pos
  exact pooled j (pos_of_mul_pos_right pos (by positivity))

theorem law_cost (P : Trial (I → Law V)) (x y : V) :
    (Fintype.card I : ℝ)⁻¹ * P.E (fun B => |Width.total B x - Width.total B y|) ≤ P.law.cost x y := by
  rw [law, Law.scale_cost, average_cost]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Trial.mono
  intro j
  have bound := (pool univ (P.val j)).gap_le_cost x y
  rw [pool_oneMass, pool_oneMass] at bound
  exact bound

theorem law_lower (sep : Separate P x y g) :
    g / Fintype.card I ≤ P.law.cost x y := by
  rw [div_eq_inv_mul]
  apply le_trans _ (P.law_cost x y)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa only [zero_add] using sep 0

theorem law_height [Nonempty I] {H : V → ℝ} {T : ℝ}
    (mean : ∀ x, P.E (fun B => Width.total B x) = Fintype.card I * (T + H x))
    (x y : V) : P.law.oneMass x - P.law.oneMass y = H x - H y := by
  have pos : (0 : ℝ) < Fintype.card I := by positivity
  rw [law_one, law_one, mean, mean, inv_mul_cancel_left₀ pos.ne',
    inv_mul_cancel_left₀ pos.ne', add_sub_add_left_eq_sub]

#print axioms average_integral
#print axioms average_one
#print axioms average_cost
#print axioms average_rising
#print axioms law_one
#print axioms law_rising
#print axioms law_cost
#print axioms law_lower
#print axioms law_height

end Trial
end GNRS.Width

namespace GNRS.Width.Display
open SimpleGraph Problem Assembly Finset

universe u

variable {V : Type u} {G : SimpleGraph V} {n k : ℕ} {l : V → V → ℝ}
  {T : Decomposition G n} {a : ℝ} {h : V → ℝ} (P : Display T l h k a)

  {I : Type} [Fintype I] [Nonempty I]
  {Q : Trial (I → Law P.X)} {r : ℝ}

/-- From final row-wise invariants to the hypotheses of the proved
order-and-variation theorem. -/
theorem compatible (mean : ∀ x, Q.E (fun B => Width.total B x) = Fintype.card I * (r + P.H x))
    (rise : ∀ i p q, ∀ j, p ∈ P.record (T.bag j) → q ∈ P.record (T.bag j) →
      orderUnit k a * P.D p q ≤ P.H q - P.H p → Q.All fun B => Rising (B i) p q) :
    P.Compatible Q.law := by
  refine ⟨Trial.law_height mean, ?_⟩
  intro t ht j p hp q hq le
  exact Trial.law_rising (fun i => rise i p q j hp hq le) t ht

#print axioms compatible

end GNRS.Width.Display
