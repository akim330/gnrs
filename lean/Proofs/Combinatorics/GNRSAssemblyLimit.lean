module

public import Proofs.Combinatorics.GNRSAssemblyTree

/-!
# Closing an additive error in a prescribed-height law

A law can have arbitrarily much constant mass and arbitrarily many
rows. Remove constant rows and collect equal labelings. Each remaining
coordinate is bounded by a single pair cost. The approximate laws
therefore give points in a common compact box of pattern weights, even
when their sample spaces and total masses vary.
-/

@[expose] public section

noncomputable section
namespace GNRS.Assembly.HeightLaw
open Finset
open scoped Classical
variable {X : Type*}

/-- The oriented height difference of a single row of unit mass. -/
private def signedBit (x y : X) (p : X → Bool) : ℝ :=
  (if p x then 1 else 0) - (if p y then 1 else 0)

/-- The cut distance of that row. Both tests vanish on constant rows. -/
private def splitBit (x y : X) (p : X → Bool) : ℝ :=
  if p x = p y then 0 else 1

variable [Fintype X]

/-- Retain only the patterns witnessed by at least one separated pair.
This also defines zero coordinates on empty and singleton spaces. -/
private def collect (L : Law X) (p : X → Bool) : ℝ :=
  if ∃ x y, p x ≠ p y then ∑ i with L.bit i = p, L.w i else 0

private lemma collect_nonneg (L : Law X) (p : X → Bool) : 0 ≤ collect L p := by
  unfold collect
  split
  · exact sum_nonneg fun i _ => L.pos i
  · exact le_rfl

/-- Evaluate a row test on the fixed space of all labelings of `X`. -/
private def test (f w : (X → Bool) → ℝ) : ℝ := ∑ p, w p * f p

private lemma continuous_test (f : (X → Bool) → ℝ) : Continuous (test f) := by
  exact continuous_finsetSum univ fun p _ => (continuous_apply p).mul continuous_const

/-- Group the original sum by pattern. The omitted fibers contribute
zero whenever the test vanishes on constant rows. -/
private lemma test_collect (L : Law X) (f : (X → Bool) → ℝ)
    (zero : ∀ p, (∀ x y, p x = p y) → f p = 0) :
    test f (collect L) = ∑ i, L.w i * f (L.bit i) := by
  rw [← sum_fiberwise univ L.bit (fun i => L.w i * f (L.bit i))]
  apply sum_congr rfl
  intro p _
  have group : (∑ i with L.bit i = p, L.w i * f (L.bit i)) =
      (∑ i with L.bit i = p, L.w i) * f p := by
    rw [sum_mul]
    exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
  rw [group,collect]
  split
  · rfl
  · rename_i same
    push Not at same
    rw [zero p same,mul_zero,mul_zero]

private lemma signed_collect (L : Law X) (x y : X) :
    test (signedBit x y) (collect L) = L.oneMass x - L.oneMass y := by
  rw [test_collect L _ (fun p hp => by simp [signedBit,hp x y])]
  simp only [Law.oneMass,signedBit,mul_sub,mul_ite,mul_one,mul_zero,sum_sub_distrib]

private lemma split_collect (L : Law X) (x y : X) :
    test (splitBit x y) (collect L) = L.cost x y := by
  rw [test_collect L _ (fun p hp => by simp [splitBit,hp x y])]
  simp only [Law.cost,splitBit,mul_ite,mul_one,mul_zero]

/-- A nonconstant pattern contributes its full weight to the cost
of any pair it separates. Constant patterns have zero collected weight. -/
private lemma collect_le (L : Law X) {M : ℝ} (hm : 0 ≤ M)
    (upper : ∀ x y, L.cost x y ≤ M) (p : X → Bool) : collect L p ≤ M := by
  by_cases active : ∃ x y, p x ≠ p y
  · obtain ⟨x,y,ne⟩ := active
    apply le_trans _ (upper x y)
    rw [← split_collect,test]
    have pos (q : X → Bool) (_ : q ∈ univ) : 0 ≤ collect L q * splitBit x y q := by
      apply mul_nonneg (collect_nonneg L q)
      unfold splitBit
      split <;> norm_num
    simpa only [splitBit,ite_eq_right ne,mul_one] using single_le_sum pos (mem_univ p)
  · rw [collect,ite_eq_right active]
    exact hm

/-- Constraints at a given slack. Heights and lower bounds remain
exact, while the upper bound is enlarged by `ε` at every pair. -/
private def trials (d : X → X → ℝ) (h : X → ℝ) (β ε : ℝ) :
    Set ((X → Bool) → ℝ) :=
  {w | ∀ x y, test (signedBit x y) w = h x - h y ∧
    β * d x y ≤ test (splitBit x y) w ∧ test (splitBit x y) w ≤ d x y + ε}

private lemma closed_trials (d : X → X → ℝ) (h : X → ℝ) (β ε : ℝ) :
    IsClosed (trials d h β ε) := by
  simp only [trials,Set.ofPred_forall,Set.ofPred_and]
  exact isClosed_iInter fun x => isClosed_iInter fun y =>
    (isClosed_eq (continuous_test (signedBit x y)) continuous_const).inter
      ((isClosed_le continuous_const (continuous_test (splitBit x y))).inter
        (isClosed_le (continuous_test (splitBit x y)) continuous_const))

variable {d : X → X → ℝ} {h : X → ℝ} {β : ℝ}

/-- Convert feasible coordinates back into a law. The pattern space
can live in a higher universe than the row index required by `Law`. -/
private lemma realize {w : (X → Bool) → ℝ} (nn : ∀ p, 0 ≤ w p)
    (ok : w ∈ trials d h β 0) : HeightLaw d h β := by
  let e := (Fintype.equivFin (X → Bool)).symm
  let L : Law X :=
    ⟨Fin (Fintype.card (X → Bool)),inferInstance,fun i => w (e i),fun i => nn (e i),e⟩
  have changeIndex (f : (X → Bool) → ℝ) : (∑ i, L.w i * f (L.bit i)) = test f w :=
    e.sum_comp (fun p => w p * f p)
  refine ⟨L,?_,?_⟩
  · intro x y
    rw [← (ok x y).1,← changeIndex]
    simp only [Law.oneMass,signedBit,mul_sub,mul_ite,mul_one,mul_zero,sum_sub_distrib]
  intro x y
  have bounds := (ok x y).2
  rw [← changeIndex,add_zero] at bounds
  simpa only [Law.cost,splitBit,mul_ite,mul_one,mul_zero] using bounds

/-- Prescribed heights and a fixed lower factor survive the removal
of an arbitrarily small additive upper error. Only finiteness of the
vertex set is required. -/
theorem of_approx
    (approx : ∀ ε : ℝ, 0 < ε → ∃ L : Law X,
      (∀ x y, L.oneMass x - L.oneMass y = h x - h y) ∧
      ∀ x y, β * d x y ≤ L.cost x y ∧ L.cost x y ≤ d x y + ε) :
    HeightLaw d h β := by
  -- Bound the nonconstant weights uniformly for all slacks at most 1.
  obtain ⟨M,upper⟩ := (Set.finite_range (fun z : X × X => d z.1 z.2 + 1)).bddAbove
  let box : Set ((X → Bool) → ℝ) := Set.Icc 0 (fun _ => max 0 M)
  have compact : IsCompact box := isCompact_Icc
  let one : Set.Ioi (0 : ℝ) := ⟨1,Set.mem_Ioi.mpr zero_lt_one⟩
  let T (ε : Set.Ioi (0 : ℝ)) := trials d h β ε.val
  have common : (box ∩ ⋂ ε, T ε).Nonempty := by
    refine compact.inter_iInter_nonempty T (fun ε => closed_trials d h β ε.val) ?_
    intro S
    -- Insert 1 before taking the minimum, including when S is empty.
    let U := insert one S
    let ε := U.min' (show U.Nonempty from ⟨one,mem_insert_self _ _⟩)
    obtain ⟨L,height,bounds⟩ := approx ε.val ε.property
    have small : ε.val ≤ 1 := U.min'_le one (mem_insert_self _ _)
    refine ⟨collect L,⟨collect_nonneg L,?_⟩,?_⟩
    · apply collect_le L (le_max_left _ _)
      intro x y
      apply (bounds x y).2.trans
      exact (add_le_add_right small _).trans
        ((show d x y + 1 ≤ M from upper ⟨(x,y),rfl⟩).trans (le_max_right _ _))
    · refine Set.mem_iInter₂.mpr fun δ hδ x y => ?_
      have le : ε.val ≤ δ.val := U.min'_le δ (mem_insert_of_mem hδ)
      rw [signed_collect,split_collect]
      exact ⟨height x y,(bounds x y).1,(bounds x y).2.trans (add_le_add_right le _)⟩
  obtain ⟨w,hw,all⟩ := common
  apply realize (w := w) hw.1
  intro x y
  have atOne := Set.mem_iInter.mp all one x y
  refine ⟨atOne.1,atOne.2.1,?_⟩
  rw [add_zero]
  exact le_of_forall_pos_le_add fun ε hε => (Set.mem_iInter.mp all ⟨ε,hε⟩ x y).2.2
end GNRS.Assembly.HeightLaw
