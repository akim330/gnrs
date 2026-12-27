import Proofs.Combinatorics.GNRSAssemblyRefreshTree
import Proofs.Combinatorics.GNRSAssemblyCoreGlue

/-!
# Reading a single global row from a finite tree sampler

In a positive history each transition preserves the bits on its input
station. Running intersection therefore identifies all occurrences of
each vertex. The joint law can be used to evaluate an arbitrary pair,
including pairs read at different nodes of the tree.
-/

noncomputable section
namespace GNRS.Assembly.Refresh
open SimpleGraph Finset

variable {V : Type*} {G : SimpleGraph V} {n : ℕ} {T : Decomposition G n}
  {σ : Type} [Fintype σ] {w : σ → ℝ} {K : Fin (n+1) → Kernel w}
  {X : Fin (n+1) → σ → V → Bool} {R : Joint n σ}

/-- Every allowed edge transition keeps the bits already assigned to
vertices occurring on both sides. -/
def Legal (T : Decomposition G n) (K : Fin (n+1) → Kernel w)
    (X : Fin (n+1) → σ → V → Bool) : Prop :=
  ∀ i, i ≠ 0 → ∀ a b, (K i).p a b ≠ 0 → ∀ x ∈ T.input i, X i b x = X (T.parent i) a x

/-- Pointwise cost of the two bits before applying the row weight. -/
def errorBit (u v : Bool) : ℝ := if u = v then 0 else 1

lemma errorBit_nonneg (u v : Bool) : 0 ≤ errorBit u v := by
  unfold errorBit
  split <;> simp

namespace Joint

/-- Use an arbitrary occurrence once and for all. The positive rows
are independent of this choice by `Realizes.bit_eq`. -/
def law (R : Joint n σ) (T : Decomposition G n) (X : Fin (n+1) → σ → V → Bool) :
    Law V where
  Ω := R.Ω
  finite := R.finite
  w := R.mass
  pos := R.pos
  bit r x := X (T.cover x).choose (R.state r (T.cover x).choose) x

namespace Realizes
variable (real : R.Realizes T K n) (ok : Legal T K X)
include real ok

private lemma same {r : R.Ω} (hr : 0 < R.mass r) {i j : Fin (n+1)} {x : V}
    (hi : x ∈ T.bag i) (hj : x ∈ T.bag j) :
    X i (R.state r i) x = X j (R.state r j) x := by
  rcases lt_trichotomy i j with lt | rfl | gt
  · have ne : j ≠ 0 := ((Fin.zero_le _).trans_lt lt).ne'
    have up := T.running lt hj hi
    exact (same hr hi up).trans (ok j ne _ _ (real.legal j (by omega) ne r hr) x
      ((Decomposition.input_iff ne).mpr ⟨hj,up⟩)).symm
  · rfl
  · have ne : i ≠ 0 := ((Fin.zero_le _).trans_lt gt).ne'
    have up := T.running gt hi hj
    exact (ok i ne _ _ (real.legal i (by omega) ne r hr) x
      ((Decomposition.input_iff ne).mpr ⟨hi,up⟩)).trans (same hr up hj)
termination_by i.val + j.val
decreasing_by
  · exact Nat.add_lt_add_left (T.earlier j ne) _
  · exact Nat.add_lt_add_right (T.earlier i ne) _

/-- In a positive history any occurrence gives the global bit. -/
theorem bit_eq {r : R.Ω} (hr : 0 < R.mass r) {i : Fin (n+1)} {x : V}
    (hx : x ∈ T.bag i) : (R.law T X).bit r x = X i (R.state r i) x :=
  real.same ok hr (T.cover x).choose_spec hx

/-- The global law has the given one-mass at any occurrence. -/
theorem oneMass {i : Fin (n+1)} {x : V} (hx : x ∈ T.bag i) :
    (R.law T X).oneMass x = ∑ a, w a * (if X i a x then 1 else 0) := by
  rw [← real.marginal i (by omega) (fun a => if X i a x then 1 else 0)]
  change (∑ r : R.Ω, if (R.law T X).bit r x then R.mass r else 0) = _
  refine sum_congr rfl fun r _ => ?_
  rcases (R.pos r).eq_or_lt with eq | lt
  · simp [← eq]
  · rw [real.bit_eq ok lt hx, mul_ite, mul_one, mul_zero]

/-- This identity retains the joint distribution at the two nodes. -/
theorem cost {i j : Fin (n+1)} {x y : V} (hx : x ∈ T.bag i) (hy : y ∈ T.bag j) :
    (R.law T X).cost x y =
      R.avg (fun r => errorBit (X i (R.state r i) x) (X j (R.state r j) y)) := by
  change (∑ r : R.Ω, if (R.law T X).bit r x = (R.law T X).bit r y then 0 else R.mass r) = _
  refine sum_congr rfl fun r _ => ?_
  rcases (R.pos r).eq_or_lt with eq | lt
  · simp [← eq]
  · simp only [real.bit_eq ok lt hx, real.bit_eq ok lt hy, errorBit, mul_ite, mul_one, mul_zero]

/-- Every pair read in a single bag has exactly its local cost. -/
theorem bag_cost {i : Fin (n+1)} {x y : V} (hx : x ∈ T.bag i) (hy : y ∈ T.bag i) :
    (R.law T X).cost x y = ∑ a, w a * errorBit (X i a x) (X i a y) :=
  (real.cost ok hx hy).trans
    (real.marginal i (by omega) (fun a => errorBit (X i a x) (X i a y)))

#print axioms errorBit_nonneg
#print axioms bit_eq
#print axioms oneMass
#print axioms cost
#print axioms bag_cost

end Realizes
end Joint
end GNRS.Assembly.Refresh
