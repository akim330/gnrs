import Proofs.Combinatorics.GNRSProbeParts

/-!
# The centered draw for each retained experiment

In `sub:combine` and `sub:unselected` of `Papers/gnrs-article.tex`, use
the same original success probabilities as the walk theorem. On each
discrete sample first find the successful demands, then apply the
simultaneous law in each further cell. The probe draw is averaged out
last. The bounds for increasing edges and for the support hold for every
individual outcome. The input of the radial walk theorem is explicit.
-/

noncomputable section
open scoped Classical
namespace GNRS.Changing.Picked
open ProbeLaw WitnessTransfer Trace SimpleGraph Problem RecordBlocks Finset

variable {X Λ Ω Ψ ι V α : Type*} [MetricSpace X] [DecidableEq ι] [Fintype ι]
  {D : Setup X Λ Ω Ψ ι} {G : SimpleGraph V} {A : Picked D} {N : Network X V G}

/-- Original distances measured on the common space, independent of
any change of lengths used in a test. -/
abbrev demand (N : Network X V G) (x y : α → V) (i : α) : ℝ :=
  dist (N.pt (x i)) (N.pt (y i))

/-- What the witness refinement has to guarantee on the finite list
of actually used experiments. -/
def Ready (N : Network X V G) (D : Setup X Λ Ω Ψ ι) (o : V)
    (I : Finset α) (x y : α → V) : Prop :=
  ∀ j ∈ D.levels, ∀ n ∈ D.tests, ∀ s : Sample Ω Ψ ι, ∀ a,
    ∀ i ∈ I, Witness D.o (N.pt (x i)) ((D.law j n).probe s (D.part j n s a))
      D.a (scale j) (D.κ * demand N x y i) →
      ∃ z, (∀ t r, r + dist t (N.pt (x i)) ≤ scale j → N.Outside o z t r) ∧
        ∃ p : G.Walk z (x i), N.SuffixBound p ((D.law j n).probe s (D.part j n s a))
          D.a (D.κ * demand N x y i)

/-- The numerical and geometric inputs required at all samples. Only the
last field asks for a simultaneous radial cut law. -/
structure Tests (A : Picked D) (N : Network X V G) (I : Finset α) (x y : α → V)
    (k : ℕ) (θ c : ℝ) where
  gc : G.Connected
  hg : Geodesic N.Piece
  ex : ¬ Minor (⊤ : SimpleGraph (Fin k)) G
  height : N.h = D.h
  hd : ∀ i ∈ I, 1 ≤ demand N x y i
  origin : V
  ready : Ready N D origin I x y
  assignment : Projection D N
  room : 100000 * D.A ≤ D.J * D.b
  pad : Chop.alpha k * D.A = 100000
  bounds : A.LocalBounds θ
  hc : 0 ≤ c
  rad : SuffixInput G (D.a / 16) θ c

/-- Demand indices for which the same sampled geometry may be used. -/
def served (A : Picked D) (N : Network X V G) (I : Finset α) (x y : α → V)
    (t : ℝ) (j n : ℕ) (s : Sample Ω Ψ ι) : Finset α :=
  I.filter fun i => (j,n) ∈ A.menu (N.pt (x i)) (demand N x y i) t ∧
    D.Success j n s (N.pt (x i)) (demand N x y i)

namespace Tests

variable {I : Finset α} {x y : α → V} {k : ℕ} {θ c : ℝ} [Fintype V] [Fintype Λ]
  (B : Tests A N I x y k θ c) (t : ℝ) {j n : ℕ}
  (hj : j ∈ D.levels) (hn : n ∈ D.tests)
include hj hn

omit [Fintype Λ] in
/-- The old-part index determined by a subcell need not be prescribed
in advance. Each successful center in it uses precisely that probe. -/
theorem local_cells (s : Sample Ω Ψ ι) :
    Cells.Local G N.height N.len (A.length N j) (A.parts B.assignment t j n s)
      (A.served N I x y t j n s) x y (c * (D.a / 8 / 8000) / 3) := by
  intro a T sub diam J hJ ends
  apply A.local_law N B.gc B.hg B.height B.bounds B.rad B.hc B.origin n s
    (D.part j n s a) diam ends
  · exact fun i hi => zero_lt_one.trans_le (B.hd i (mem_filter.mp (hJ hi)).1)
  · exact fun i hi => (A.eligible _ _ _ (mem_filter.mp (hJ hi)).2.1).2.1
  · intro i hi
    obtain ⟨hi',_,hs⟩ := mem_filter.mp (hJ hi)
    have ht := A.test_part B.assignment (B.hd i hi') hs (sub (ends i hi).1)
    exact B.ready j hj n hn s a i hi' ht.2.2

include B

/-- Keep one scalar draw for each outcome of the original experiment,
including outcomes of mass zero. -/
theorem draw_on (s : Sample Ω Ψ ι) :
    ∃ Q : Draw V, (∀ v, Q.mean v = 0) ∧
      (∀ v z, G.Adj v z → N.height v < N.height z → ∀ r,
        Q.f r v - Q.f r z ≤ 3 * distance G (A.length N j) v z) ∧
      (∀ v, ¬ A.active t j n (N.pt v) → ∀ r, Q.f r v = 0) ∧
      ∀ i ∈ A.served N I x y t j n s, Q.Gain (x i) (y i)
        (Cells.gain k (c * (D.a / 8 / 8000) / 3) * demand N x y i) := by
  obtain ⟨Q, he, hu, hz, hg⟩ := (A.parts B.assignment t j n s).draw
    B.gc (A.lengths N j) B.ex (B.local_cells t hj hn s) (by
      intro i hi
      obtain ⟨hi',hm,hs⟩ := mem_filter.mp hi
      exact A.first_weight B.assignment B.gc B.hg B.room B.pad (B.hd i hi') hm hs)
  refine ⟨Q, he, hu, fun v hv => hz v fun _ h => hv h.1, ?_⟩
  intro i hi
  have hi' := hg i hi
  rw [exact_dist N B.hg] at hi'
  exact hi'

/-- Average over the probe law only after fixing all the successful
parts. Each term is paid by its own unconditional probability. -/
theorem draw :
    ∃ Q : Draw V, (∀ v, Q.mean v = 0) ∧
      (∀ v z, G.Adj v z → N.height v < N.height z → ∀ r,
        Q.f r v - Q.f r z ≤ 3 * distance G (A.length N j) v z) ∧
      (∀ v, ¬ A.active t j n (N.pt v) → ∀ r, Q.f r v = 0) ∧
      ∀ i ∈ I, (j,n) ∈ A.menu (N.pt (x i)) (demand N x y i) t →
        Q.Gain (x i) (y i) (Cells.gain k (c * (D.a / 8 / 8000) / 3) *
          demand N x y i * chance D (N.pt (x i)) (demand N x y i) j n) := by
  choose P he hu hz hp using B.draw_on t hj hn
  let E := D.law j n
  obtain ⟨Q,hQ,hs,hr⟩ := Draw.mixture E.outcomes E.mass E.nonneg
    (experiment_total (D.coarse j n) (D.fine j n) D.h D.lip) P
  refine ⟨Q, ?_, ?_, ?_, ?_⟩
  · intro v
    simp only [hQ, he, mul_zero, sum_const_zero]
  · intro v z e up r
    obtain ⟨s, _, m, hm⟩ := hr r
    rw [hm]
    exact hu s v z e up m
  · intro v hv r
    obtain ⟨s, _, m, hm⟩ := hr r
    rw [hm]
    exact hz s v hv m
  · intro i hi hm u
    rw [hs, D.chance_eq, mul_sum]
    apply sum_le_sum
    intro s hs
    split
    · rename_i hy
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (hp s i (mem_filter.mpr ⟨hi,hm,hy⟩) u) (E.nonneg s hs)
    · rw [mul_zero]
      exact mul_nonneg (E.nonneg s hs) ((P s).spread_nonneg _ _ _)

#print axioms local_cells
#print axioms draw_on
#print axioms draw

end Tests
end GNRS.Changing.Picked
