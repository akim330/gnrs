import Proofs.Combinatorics.GNRSWidthAvoidEvents
import Proofs.Combinatorics.GNRSWidthRecording
import Proofs.Combinatorics.GNRSChopGraph

/-!
# Padded partitions on the pendant metric

For `sub:widthsep` and `sub:widthbag` in `Papers/gnrs-article.tex`,
lift a partition of the original graph at half the target diameter.
Stems of length at most a quarter diameter join their bases. All
longer stems are isolated. Any ball of the new padding radius
containing distinct points has only short stems.
-/

noncomputable section
open scoped Classical
namespace GNRS.Width
open SimpleGraph Problem Assembly Chop

/-- The fraction of the diameter used for a closed padded ball. -/
def radius (k : ℕ) := alpha (k+1) / 2

theorem radius_pos (k : ℕ) : 0 < radius k := half_pos (alpha_pos _)

theorem radius_le (k : ℕ) : radius k ≤ 1/8 := by
  unfold radius
  linarith only [alpha_le (k+1)]

/-- All parts have weak diameter at most `r`. Labels need only
represent equivalence classes. -/
def Parts {X : Type*} (D : X → X → ℝ) (r : ℝ) (label : X → X) : Prop :=
  ∀ x y, label x = label y → D x y ≤ r

/-- The whole closed ball at a specified center lies in one part. -/
def Padded {X : Type*} (D : X → X → ℝ) (p r : ℝ) (x : X) (label : X → X) : Prop :=
  ∀ y, D x y ≤ p*r → label y = label x

/-- The diameter and padding conditions for a finite random partition. -/
structure PaddingTrial {X : Type*} (D : X → X → ℝ) (p π r : ℝ)
    (Q : Trial (X → X)) : Prop where
  parts : Q.All (Parts D r)
  pad : ∀ x, π ≤ Q.chance (Padded D p r x)

namespace Display

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {n k : ℕ} {l : V → V → ℝ}
  {T : Decomposition G n} {a : ℝ} {h : V → ℝ} (P : Display T l h k a) {r : ℝ}

theorem padded (hr : 0 < r) :
    ∃ Q : Trial (P.X → P.X), PaddingTrial P.D (radius k) (prob (k+1)) r Q := by
  obtain ⟨L,diam,hit⟩ := P.hl.partition P.gc (T.excludes P.width) (half_pos hr)
  let lift (i : Word (k+1)) (x : P.X) :=
    if P.stem x ≤ r/4 then Sum.inl (L i (P.foot x)) else x
  let Q : Trial (P.X → P.X) :=
    ⟨Word (k+1), inferInstance, fun _ => prob (k+1), fun _ => prob_pos _,
      prob_total _, lift⟩
  have short (v : V) : P.stem (.inl v) ≤ r/4 := by
    simp only [stem,R,mul_zero]
    positivity
  refine ⟨Q, ?_, ?_⟩
  · intro i x y eq
    change lift i x = lift i y at eq
    unfold lift at eq
    split at eq <;> split at eq
    · rename_i hx hy
      have base := diam i _ _ (Sum.inl.inj eq)
      exact (P.D_le _ _).trans (by linarith only [hx,hy,base])
    · rename_i _ hy
      exact (hy (eq ▸ short _)).elim
    · rename_i hx _
      exact (hx (eq.symm ▸ short _)).elim
    · rw [eq, P.D_self]
      exact hr.le
  intro x
  obtain ⟨i,hi⟩ := hit (P.foot x)
  apply Q.chance_one _ (i := i)
  intro y near
  by_cases eq : x = y
  · rw [eq]
  have size : radius k * r ≤ r/4 := by
    linarith only [hr, mul_le_mul_of_nonneg_right (radius_le k) hr.le]
  have d := P.hl.dist_nonneg P.gc (P.foot x) (P.foot y)
  rw [D, ite_eq_right eq] at near
  have tx : P.stem x ≤ r/4 := by
    linarith only [size,d,near,P.stem_nonneg y]
  have ty : P.stem y ≤ r/4 := by
    linarith only [size,d,near,P.stem_nonneg x]
  have close : distance G l (P.foot x) (P.foot y) ≤ alpha (k+1) * (r/2) := by
    unfold radius at near
    linarith only [near,P.stem_nonneg x,P.stem_nonneg y]
  change lift i y = lift i x
  simp only [lift,ite_eq_left tx,ite_eq_left ty,hi _ close]

end Display

#print axioms radius_pos
#print axioms radius_le
#print axioms Display.padded

end GNRS.Width
