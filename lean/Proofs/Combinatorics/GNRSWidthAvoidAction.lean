import Proofs.Combinatorics.GNRSWidthAvoidNames

/-!
# Following two columns to their joint launch

A pair at one bag has fixed threshold integrals before the first
refresh. During reverse assembly both columns pass unchanged to each
parent throughout the active run. At its first input use the local
two-column comparison. A temporary comparison takes no parent steps.
-/

noncomputable section
open scoped Classical
namespace GNRS.Width.Avoid
open Finset Assembly Runs SimpleGraph

variable {V X : Type*} {G : SimpleGraph V} {n k m r : ℕ}
  {T : Decomposition G n} {d : V → V → ℝ} {active : Fin (n+1) → Finset ℤ}
  {i : Fin (n+1)} {e : Option ℤ} {M β γ : ℝ} {H : X → ℝ}
  [PseudoMetricSpace X] [Fintype X] {C : Setup k m r M β γ} {U : Room H}

/-- What one input does to the fixed columns for every live name.
The tree and its active scales use true vertices `V`, whereas the
procedure uses the enlarged display `X`. -/
structure Action (T : Decomposition G n) (d : V → V → ℝ)
    (L : Finset ℤ) (B : Set X) (Q : Option ℤ → Trial (X → ℝ))
    (i : Fin (n+1)) (P F : Plot (Option ℤ) C U) : Prop where
  old : ∀ e ∈ names L, e ∉ starts T d i L → P.Holds F e
  fresh : ∀ e ∈ starts T d i L, ∀ x y, P.Fixed e x → P.Fixed e y →
    ∀ s p : ℝ, 0 < s → s ≤ U.size →
      (∀ h0, Prepared dist H h0 C.a → p ≤ (Q e).chance (PairTest h0 C.a B x y s)) →
      F.Earn x (some y) (p*s)

/-- First narrow to the incoming interface, then make exactly the
launches starting here with all other active names protected. -/
theorem act (T : Decomposition G n) (d : V → V → ℝ) (i : Fin (n+1))
    (P : Plot (Option ℤ) C U) (L : Finset ℤ) (cap : L.card + 1 ≤ r)
    {R : X → ℝ} {A B : Set X} {π : X → X} (sub : B ⊆ P.face)
    (S : Station dist H R A B π k m M β)
    (Q : Option ℤ → Trial (X → ℝ)) (free : ∀ e, (Q e).All (Free dist B)) :
    ∃ F : Plot (Option ℤ) C U, F.region = P.region ∧ F.face = B ∧ P.Passes F ∧ Action T d L B Q i P F := by
  let Z := P.narrow sub
  have pass : P.Embeds Z := Plot.narrow_embed sub
  obtain ⟨F,face,region,same,locked,tests⟩ := Z.batch S Q free
    (names L) (starts T d i L) ((names_card le_rfl).trans cap) (starts_sub T d i L)
  refine ⟨F,region,face,pass.toPasses.trans same,?_,?_⟩
  · intro e live old
    exact (pass.holds e).trans (locked e live old)
  intro e fresh x y hx hy s p pos small test
  exact tests e fresh x y ((pass.holds e).fixed hx) ((pass.holds e).fixed hy)
    s p pos small test

/-- The source bag depends only on the active run in the true graph.
The induction traverses parent edges until that bag is reached. -/
theorem follow {B : Fin (n+1) → Set X}
    {Q : Fin (n+1) → Option ℤ → Trial (X → ℝ)}
    {P F : Fin (n+1) → Plot (Option ℤ) C U}
    (spec : ∀ i z, z ∈ active i ↔ Active d (T.input i) (2^z))
    (rule : ∀ i, Action T d (active i) (B i) (Q i) i (P i) (F i))
    (glue : ∀ i, i ≠ 0 → (F i).Embeds (P (T.parent i)))
    (live : e ∈ names (active i)) {x y : X}
    (hx : (P i).Fixed e x) (hy : (P i).Fixed e y)
    {s p : ℝ} (pos : 0 < s) (small : s ≤ U.size)
    (test : ∀ h0, Prepared dist H h0 C.a →
      p ≤ (Q (source T d i e) e).chance (PairTest h0 C.a (B (source T d i e)) x y s)) :
    (F (source T d i e)).Earn x (some y) (p*s) := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    by_cases fresh : e ∈ starts T d i (active i)
    · have eq := (mem_filter.mp fresh).2
      rw [eq] at test ⊢
      exact (rule i).fresh e fresh x y hx hy s p pos small test
    obtain ⟨ne,prev,eq⟩ := continuing spec live fresh
    have keep := ((rule i).old e live fresh).trans ((glue i ne).holds e)
    rw [eq] at test ⊢
    exact ih _ (T.earlier i ne) prev (keep.fixed hx) (keep.fixed hy) test

#print axioms Action
#print axioms act
#print axioms follow

end GNRS.Width.Avoid
