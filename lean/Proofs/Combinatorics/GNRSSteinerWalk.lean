import Proofs.Combinatorics.GNRSProblem

/-!
# Walk estimates for deterministic terminal contractions

The scattering argument in `Research/GNRSTerminalContractions.md` needs
two ways to charge a walk. On one scale we may skip repeated labels
and pay for the intervening subwalks. Across scales we cut the walk at
the first edge that would take the cost above a prescribed budget.
Both arguments work with a scalar potential, including the distance
in the terminal quotient to a fixed destination.

We use Mathlib's `SimpleGraph.Walk.mem_support_iff_exists_append` and
the support lemmas for concatenation. No choice of simple paths or of
a consistent system of shortest paths is necessary.
-/

noncomputable section
open scoped Classical
namespace GNRS.Steiner
open SimpleGraph Problem Finset

variable {V : Type*} {G : SimpleGraph V} {l : V → V → ℝ} {x y : V}

/-- A walk lying in a vertex set, with both endpoints included. -/
def Inside (S : Set V) (p : G.Walk x y) : Prop :=
  ∀ z ∈ p.support, z ∈ S

/-- Stop at the first vertex outside `S`, retaining the edge into it.
The other possibility is that the entire walk lies in `S`. -/
theorem first_exit (S : Set V) (p : G.Walk x y) (hx : x ∈ S) :
    Inside S p ∨ ∃ (a b : V) (q : G.Walk x a) (e : G.Adj a b) (r : G.Walk b y),
      p = q.append (.cons e r) ∧ Inside S q ∧ b ∉ S := by
  induction p with
  | nil => exact .inl (by simpa [Inside] using hx)
  | @cons x z y e p ih =>
    by_cases hz : z ∈ S
    · rcases ih hz with h | ⟨a, b, q, f, r, h, hq, hb⟩
      · exact .inl (by simpa [Inside, hx] using h)
      · exact .inr ⟨a, b, .cons e q, f, r, by rw [h]; rfl,
          by simpa [Inside, hx] using hq, hb⟩
    · exact .inr ⟨x, z, .nil, e, p, rfl, by simpa [Inside] using hx, hz⟩

/-- Skip through the last visit to `S`. If the walk does not end
in `S`, retain the leaving edge and the whole remaining suffix. -/
theorem last_visit (S : Set V) (p : G.Walk x y) (hx : x ∈ S) :
    y ∈ S ∨ ∃ (a b : V) (q : G.Walk x a) (e : G.Adj a b) (r : G.Walk b y),
      p = q.append (.cons e r) ∧ a ∈ S ∧ Inside Sᶜ r := by
  by_cases h : y ∈ S
  · exact .inl h
  rcases first_exit Sᶜ p.reverse h with hp | ⟨a, b, q, e, r, hp, hq, hb⟩
  · exact False.elim (hp _ p.reverse.end_mem_support hx)
  refine .inr ⟨b, a, r.reverse, e.symm, q.reverse, ?_, by simpa using hb, ?_⟩
  · have H := congrArg Walk.reverse hp
    simpa [Walk.reverse_append, Walk.reverse_cons, ← Walk.append_assoc] using H
  · simpa [Inside] using hq

/-- Cut at the edge leaving a maximal initial block of cost at most
`a`. The following block starts at the other endpoint of that edge. -/
theorem split_budget (G : SimpleGraph V) (l : V → V → ℝ) {a : ℝ} (ha : 0 ≤ a)
    (p : G.Walk x y) (hp : a < Signed.cost l p) :
    ∃ (v w : V) (q : G.Walk x v) (e : G.Adj v w) (r : G.Walk w y),
      p = q.append (.cons e r) ∧ Signed.cost l q ≤ a ∧ a < Signed.cost l q + l v w := by
  induction p generalizing a with
  | nil => exact False.elim (hp.not_ge ha)
  | @cons x z y e p ih =>
    by_cases h : a < l x z
    · exact ⟨x, z, .nil, e, p, rfl, ha, by simpa using h⟩
    rw [Signed.cost_cons] at hp
    obtain ⟨v, w, q, f, r, H, hq, he⟩ := ih (sub_nonneg.mpr (le_of_not_gt h)) (by linarith)
    exact ⟨v, w, .cons e q, f, r, by rw [H]; rfl,
      by rw [Signed.cost_cons]; linarith, by rw [Signed.cost_cons]; linarith⟩

/-- Any point on a walk is at distance at most its total cost from
the start. This also holds when some edges have cheaper detours. -/
theorem dist_support [Fintype V] (gc : G.Connected) (hl : Lengths G l)
    (p : G.Walk x y) {z : V} (hz : z ∈ p.support) :
    distance G l x z ≤ Signed.cost l p := by
  obtain ⟨q, r, rfl⟩ := Walk.mem_support_iff_exists_append.mp hz
  rw [Signed.cost_append]
  exact (hl.dist_le gc q).trans (le_add_of_nonneg_right (hl.cost_nonneg r))

#print axioms first_exit
#print axioms last_visit
#print axioms split_budget
#print axioms dist_support

end GNRS.Steiner
