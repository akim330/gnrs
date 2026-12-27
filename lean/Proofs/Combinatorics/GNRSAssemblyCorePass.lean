import Proofs.Combinatorics.GNRSAssemblyCoreLift
import Proofs.Combinatorics.SampledExtension

/-!
# Lifting before averaging on a tree of pieces

This proves `eq:fluctuate` and the recursive law-passing step in §7 of
`Papers/gnrs-article.tex`. Supply a finite random upper law at every bag.
The average upper law at the parent must be dominated on the adhesion by
*each* upper law at the child. In the article this is where the list
comparison on the adhesion is needed.

Inductively keep an actual law dominated by the local average. Extend its
trace separately under every upper law at the child, then average. The
fluctuations of the individual one-masses therefore survive as a lower
bound on the cost. Finally glue the exact marginals on the entire tree.
-/

noncomputable section
namespace GNRS.Assembly

open Finset

variable {V : Type*}

namespace Law

/-- Disagreement dominates the absolute difference of one-masses
even without any prescribed height or normalization. -/
lemma gap_le_cost (L : Law V) (x y : V) : |L.oneMass x - L.oneMass y| ≤ L.cost x y := by
  unfold oneMass cost
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i _
  cases L.bit i x <;> cases L.bit i y <;> simp [abs_of_nonneg (L.pos i)]

/-- A mixture integrates every test by first evaluating it at each law. -/
lemma integral_mixture {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (pos : ∀ i, 0 ≤ w i)
    (L : Ω → Law V) (F : (V → Bool) → ℝ) :
    (Sampling.mixture w pos (fun _ => id) L).integral F =
      ∑ i, w i * (L i).integral F := by
  simp only [integral, Sampling.mixture, Function.comp_id, mul_sum, mul_assoc]
  erw [Fintype.sum_sigma]

end Law

/-- The finitely supported proposal at one bag. The auxiliary choice
`i` is sampled before choosing a row of the proposed cut measure. -/
structure Proposal (V : Type*) where
  Ω : Type
  finite : Fintype Ω
  w : Ω → ℝ
  pos : ∀ i, 0 ≤ w i
  total : ∑ i, w i = 1
  law : Ω → Law V

attribute [instance] Proposal.finite

namespace Proposal

variable (P : Proposal V)

/-- Averaging the *proposed* laws gives an upper bound for every
submodular test of the actual law. -/
def average : Law V := Sampling.mixture P.w P.pos (fun _ => id) P.law

/-- Mean absolute gap before averaging the proposed one-masses. -/
def fluctuation (x y : V) : ℝ :=
  ∑ i, P.w i * |(P.law i).oneMass x - (P.law i).oneMass y|

/-- A realization with both halves of `eq:fluctuate`. Submodular
domination contains the upper bound and preserves all one-masses. -/
def Realizes (N : Law V) : Prop :=
  N.Below P.average Set.univ ∧ ∀ x y, P.fluctuation x y ≤ N.cost x y

lemma average_realizes : P.Realizes P.average := by
  refine ⟨fun _ _ _ => le_rfl, fun x y => ?_⟩
  rw [average, Sampling.cost_mixture]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ((P.law i).gap_le_cost x y) (P.pos i)

/-- Lift each outcome separately, preserving the same incoming trace.
This step applies also when an outcome has zero weight. -/
theorem fluctuate [Fintype V] {X : Set V} {L : Law V}
    (h : ∀ i, L.Below (P.law i) X) :
    ∃ N : Law V, N.AgreeOn L X ∧ P.Realizes N := by
  choose A trace upper using fun i => (h i).lift
  refine ⟨Sampling.mixture P.w P.pos (fun _ => id) A, ?_, ?_, ?_⟩
  · intro F hf
    rw [Law.integral_mixture]
    simp only [fun i => trace i F hf, ← sum_mul, P.total, one_mul]
  · intro F hf hs
    rw [average, Law.integral_mixture, Law.integral_mixture]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (upper i F hf hs) (P.pos i)
  · -- Every individual lift has the same one-masses as its proposal.
    -- Take the absolute difference at this stage to avoid cancellation.
    intro x y
    rw [Sampling.cost_mixture]
    apply sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (P.pos i)
    rw [← (upper i).oneMass (Set.mem_univ x), ← (upper i).oneMass (Set.mem_univ y)]
    exact (A i).gap_le_cost x y

end Proposal

namespace Decomposition

variable {G : SimpleGraph V} {n : ℕ} (T : Decomposition G n)

/-- Make dependent choices along the parent edges. Each child may use
its parent's actual value, and siblings need not make the same choice. -/
theorem chooseAlong {D : Fin (n+1) → Type*}
    (fits : ∀ i, D i → D (T.parent i) → Prop)
    (root : D 0) (child : ∀ i, i ≠ 0 → ∀ p, ∃ q, fits i q p) :
    ∃ d : ∀ i, D i, ∀ i, i ≠ 0 → fits i (d i) (d (T.parent i)) := by
  have step (i : Fin (n+1)) (prev : ∀ j, j < i → D j) :
      ∃ q : D i, ∀ hi : i ≠ 0, fits i q (prev (T.parent i) (T.earlier i hi)) := by
    by_cases hi : i = 0
    · subst i
      exact ⟨root, fun h => (h rfl).elim⟩
    obtain ⟨q,hq⟩ := child i hi (prev _ (T.earlier i hi))
    exact ⟨q,fun _ => hq⟩
  choose next spec using step
  let wf : WellFounded ((· < ·) : Fin (n+1) → Fin (n+1) → Prop) := wellFounded_lt
  let d := wf.fix next
  refine ⟨d, fun i hi => ?_⟩
  change fits i (wf.fix next i) (d _)
  rw [wf.fix_eq next i]
  exact spec i _ hi

/-- Recursive step of §7 for fixed preparations. The hypotheses concern
only proposed laws. The result gives a single global height law and a
simultaneous lower bound on each bag. No loss depends on the number of
bags between that bag and the root. -/
theorem pass [Fintype V] {l : V → V → ℝ} (gc : G.Connected) (hl : Problem.Lengths G l)
    (P : Fin (n+1) → Proposal V)
    (incoming : ∀ i, i ≠ 0 → ∀ a, (P (T.parent i)).average.Below ((P i).law a) (T.input i))
    (h : V → ℝ)
    (height : ∀ i, ∀ x ∈ T.bag i, ∀ y ∈ T.bag i,
      (P i).average.oneMass x - (P i).average.oneMass y = h x - h y)
    (upper : ∀ x y, G.Adj x y →
      ∃ i, x ∈ T.bag i ∧ y ∈ T.bag i ∧ (P i).average.cost x y ≤ l x y) :
    ∃ N : Law V, (∀ x y, N.oneMass x - N.oneMass y = h x - h y) ∧
      (∀ x y, N.cost x y ≤ Problem.distance G l x y) ∧
      ∀ i, N.Below (P i).average (T.bag i) ∧
        ∀ x ∈ T.bag i, ∀ y ∈ T.bag i, (P i).fluctuation x y ≤ N.cost x y := by
  -- Pass the actual law, using the domination invariant only to
  -- authorize the next lift. The exact traces are then ready for gluing.
  let D (i : Fin (n+1)) := {L : Law V // (P i).Realizes L}
  let fits (i : Fin (n+1)) (q : D i) (p : D (T.parent i)) := q.val.AgreeOn p.val (T.input i)
  have child (i : Fin (n+1)) (hi : i ≠ 0) (p : D (T.parent i)) : ∃ q, fits i q p := by
    have less := p.property.1.mono (Set.subset_univ (T.input i))
    obtain ⟨N,trace,good⟩ := (P i).fluctuate fun a => less.trans (incoming i hi a)
    exact ⟨⟨N,good⟩,trace⟩
  obtain ⟨d,hd⟩ := T.chooseAlong fits ⟨_,(P 0).average_realizes⟩ child
  -- Every edge need only be controlled in one piece that carries it.
  have ht (i : Fin (n+1)) (x : V) (hx : x ∈ T.bag i) (y : V) (hy : y ∈ T.bag i) :
      (d i).val.oneMass x - (d i).val.oneMass y = h x - h y := by
    have eq := (d i).property.1
    rw [eq.oneMass (Set.mem_univ x), eq.oneMass (Set.mem_univ y)]
    exact height i x hx y hy
  have bound (x y : V) (e : G.Adj x y) :
      ∃ i, x ∈ T.bag i ∧ y ∈ T.bag i ∧ (d i).val.cost x y ≤ l x y := by
    obtain ⟨i,hx,hy,hi⟩ := upper x y e
    exact ⟨i,hx,hy,((d i).property.1.cost (Set.mem_univ x) (Set.mem_univ y)).trans hi⟩
  obtain ⟨N,keep,hm,hc⟩ := T.glue_height gc hl (fun i => (d i).val) hd h ht bound
  refine ⟨N,hm,hc,fun i => ⟨?_,?_⟩⟩
  · exact (keep i).below.trans ((d i).property.1.mono (Set.subset_univ _))
  · intro x hx y hy
    exact ((d i).property.2 x y).trans_eq ((keep i).cost hx hy).symm

end Decomposition

#print axioms Law.gap_le_cost
#print axioms Law.integral_mixture
#print axioms Proposal.average_realizes
#print axioms Proposal.fluctuate
#print axioms Decomposition.chooseAlong
#print axioms Decomposition.pass

end GNRS.Assembly
