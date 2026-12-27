module

public import Proofs.Combinatorics.GNRSWidthAvoidPair
public import Proofs.Combinatorics.GNRSAssemblyScheduleArrival

/-!
# Separator schedule interface

The one-column comparison of `sub:widthsep` in `Papers/gnrs-article.tex`
is conditional on all earlier preparations. The tested point `p` may
differ from the actual column `z` at retirement. One subtraction pays
for the movement. All tests use the same averaged law.
-/

@[expose] public section

noncomputable section
namespace GNRS.Width.Display
open SimpleGraph Problem Assembly

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {n k : ℕ} {l : V → V → ℝ}
  {T : Decomposition G n} {a : ℝ} {h : V → ℝ} (P : Display T l h k a)

/-- Output required from the separator schedule for every family of
fresh blocks. The four times are the separating edge, the launch, the
test station and the chosen column's occurrence. -/
def SeparatorEngine (α : ℝ) (N : ℕ) : Prop :=
  let _ := P.hl.metric P.gc
  ∀ (W : Pieces T k) (o : V) (ho : o ∈ T.bag 0) (K : ℝ)
    (Q : Fin (n+1) → Trial (P.X → ℝ)),
    (∀ b, (Q b).All (Free P.D (P.record (T.launchSet o b)))) →
    ∃ L : Law P.X, P.Compatible L ∧
      ∀ i j, ∀ x, ∀ hx : x ∈ T.bag i, ∀ y ∈ T.bag j,
      let C := T.chain i
      let A := C.route W P.gc P.hl hx ho
      ∀ s a t u : ℕ, 0 < s → s ≤ t → a ≤ t → t ≤ C.depth →
      t ≤ u → u ≤ C.depth + 1 → u ≤ A.retire K a → ¬ T.Below j (C.node s) →
      ∀ z ∈ A.P u, ∀ (p : V) (r ρ : ℝ), 0 < r → (∃ v w, r ≤ distance G l v w) →
        (∀ h0, Prepared P.D P.H h0 α → ρ ≤ (Q (C.node a)).chance
          (Pass h0 α (P.record (T.launchSet o (C.node t))) (.inl p) r)) →
        (ρ*(r/2) - distance G l p z) / (N:ℝ) ≤ L.cost (.inl z) (.inl y)

end GNRS.Width.Display
