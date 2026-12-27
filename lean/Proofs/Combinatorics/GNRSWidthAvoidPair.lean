module

public import Proofs.Combinatorics.GNRSWidthAvoidField
public import Proofs.Combinatorics.GNRSWidthRestriction
public import Proofs.Combinatorics.GNRSAssemblyScheduleActive

/-!
# Common-bag schedule interface

Specify the use of the two-column estimate from `sub:widthbag` of
`Papers/gnrs-article.tex`. A missing scale denotes the temporary pair.
The same trial law and the same slot budget must realize every test
throughout the tree. This is an intermediate proposition, quantified
over the entire finite family of independent launch trials.
-/

@[expose] public section

namespace GNRS.Width.Display
open SimpleGraph Problem Assembly

variable {V : Type*} {G : SimpleGraph V} {n k : ℕ} {l : V → V → ℝ}
  {T : Decomposition G n} {a : ℝ} {h : V → ℝ} (P : Display T l h k a)

/-- Output of the common-bag schedule with a budget of `R` active runs
and `N` total slots. The distance is tested at any pair in a bag. -/
def PairEngine (α : ℝ) (N R : ℕ) : Prop :=
  ∀ active : Fin (n+1) → Finset ℤ, (∀ i, (active i).card ≤ R) →
    (∀ i z, z ∈ active i ↔ Runs.Active (distance G l) (T.input i) (2^z)) →
    ∀ Q : Fin (n+1) → Option ℤ → Trial (P.X → ℝ),
      (∀ i e, (Q i e).All (Free P.D (P.record (T.input i)))) →
      ∃ L : Law P.X, P.Compatible L ∧ ∀ i (e : Option ℤ),
        (∀ z, e = some z → z ∈ active i) →
        let b := e.elim i (fun z => T.runStart (distance G l) (2^z) i)
        ∀ x ∈ T.bag i, ∀ y ∈ T.bag i, ∀ s p : ℝ, 0 < s → s ≤ distance G l x y →
          (∀ h0, Prepared P.D P.H h0 α → p ≤ (Q b e).chance
            (PairTest h0 α (P.record (T.input b)) (.inl x) (.inl y) s)) →
          p*s / (N:ℝ) ≤ L.cost (.inl x) (.inl y)

end GNRS.Width.Display
