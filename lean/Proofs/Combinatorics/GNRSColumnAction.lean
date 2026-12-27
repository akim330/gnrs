module

public import Proofs.Combinatorics.GNRSColumnPlane
public import Proofs.Combinatorics.GNRSColumnDraw
public import Proofs.Combinatorics.GNRSColumnSeparationHit

/-!
# The two systems at one scale

System 0 is refined into components, system 1 keeps the original bits.
Each outcome stores the two transient fields in their old orientations,
as well as both new states. The success event depends on these same
numerical fields. Its two alternatives are the exact hypotheses of
`Schedule.gap_hit` and `Schedule.barrier_hit`.
-/

@[expose] public section

noncomputable section
namespace GNRS.Column.Root
open SimpleGraph Problem Separation

variable {V : Type*} {G : SimpleGraph V} {l : V → V → ℝ} {o : V} {R : Root G l o}

/-- The two chart systems of an execution. -/
abbrev Duo (R : Root G l o) := Fin 2 → Plane (R.Index × ℝ)

/-- A transient field in the input chart of each system. -/
abbrev Signal (R : Root G l o) := Fin 2 → R.Index × ℝ → ℝ

/-- The two outputs of a choice made at one scale. -/
structure Change (R : Root G l o) where
  next : R.Duo
  P : R.Signal

namespace Links
open Schedule

variable {D : R.Links} {r b : ℝ} {F : R.Duo} {P : R.Signal} {x y : V}

/-- The initial state for every residue class. -/
def fresh (R : Root G l o) : R.Duo := fun _ => Plane.start

/-- The ball around the original vertex has one identifier in each system. -/
def Together (D : R.Links) (F : R.Duo) (x : V) (t : ℝ) :=
  ∀ s, (F s).common D.metric (point R x) t

/-- A successful numeric certificate. In the tip case the sign must
be identical at the two endpoints and at the fixed tip. -/
inductive Pays (D : R.Links) (r b : ℝ) (F : R.Duo) (P : R.Signal) (x y : V) : Prop
  | gap (s : Fin 2)
      (same : (F s).name (point R y) = (F s).name (point R x))
      (large : b*r ≤ |(point R x).2 - (point R y).2| ∨
        b*r ≤ |P s (point R x) - P s (point R y)|)
  | tip (q : R.Index × ℝ) (bar : D.Barrier x y q)
      (same : (F 0).name (point R y) = (F 0).name (point R x))
      (tipName : (F 0).name q = (F 0).name (point R x))
      (σ : Bool)
      (high : ∀ z ∈ ({point R x,point R y} : Set (R.Index × ℝ)),
        2*b*r ≤ (z.2 + withSign σ (P 0 z)) - (q.2 + withSign σ (P 0 q)))

/-- The next states and their transient fields satisfy the local rules. -/
def Legal (D : R.Links) (r : ℝ) (F : R.Duo) (a : R.Change) :=
  ∀ s, Plane.Edit D.metric Prod.snd r (F s) (a.next s) (a.P s)

/-- All requirements for one distribution, conditional on the
current state. The allowed outputs can encode a scale-dependent
invariant. No pair is chosen before drawing this distribution. -/
structure OneStep (D : R.Links) (r p b C ρ η : ℝ) (F : R.Duo)
    (valid : R.Duo → Prop) (A : Draw R.Change) : Prop where
  legal : ∀ j, D.Legal r F (A.out j)
  next : ∀ j, valid (A.out j).next
  persistence : ∀ x t, 0 < t → t/r ≤ ρ → D.Together F x t →
    A.prob (fun a => ¬ D.Together a.next x t) ≤ C*(t/r + η)
  success : ∀ x y, r ≤ distance G l x y → distance G l x y < 2*r →
    D.Together F x (20*r) → p ≤ A.prob (fun a => D.Pays r b F a.P x y)

/-- A certificate for smaller constants is immediate by monotonicity. -/
lemma Pays.weaken (h : D.Pays r b F P x y) (hr : 0 ≤ r) {b' : ℝ} (le : b' ≤ b) :
    D.Pays r b' F P x y := by
  have hle := mul_le_mul_of_nonneg_right le hr
  cases h with
  | gap s same large => exact .gap s same (large.imp hle.trans hle.trans)
  | tip q bar same tipName σ high =>
    refine .tip q bar same tipName σ fun z hz => ?_
    linarith only [hle,high z hz]
end Links
end GNRS.Column.Root
