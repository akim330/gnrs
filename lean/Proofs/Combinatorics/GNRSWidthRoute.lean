import Proofs.Combinatorics.GNRSWidthLocate

/-!
# A test along the full reservation path

First move the centered column from its final occurrence to the
test station. There perform the one-column refresh. Move the
resulting conditional estimate to the original launch and integrate
the launch coefficients. The comparison branch may enter during
this second movement, or later on the way to the root.
-/

noncomputable section
open scoped Classical
namespace GNRS.Width
open Assembly SimpleGraph Finset Relation

namespace Branch

variable {V : Type*} {G : SimpleGraph V} {n : ℕ} {D : Decomposition G n}
  {b c d j : Fin (n+1)} {s : Finset (Fin (n+1))}

variable [PseudoMetricSpace V] [Fintype V]
  {H : V → ℝ} {k m r : ℕ} {M β γ : ℝ}
  {C : Setup k m r M β γ} {T : Room H}


variable {F A U : Fin (n+1) → Plot ℕ C T}
  {old : Fin (n+1) → Finset ℕ} {time : Fin (n+1) → ℕ}
  {B : Fin (n+1) → Set V} {Q : Fin (n+1) → Trial (V → ℝ)}
  {node : ℕ → Fin (n+1)} {a t v : ℕ} {x y p : V} {d ρ : ℝ}
  {data : Fin (n+1) → Plot ℕ C T → Plot ℕ C T → Prop}


variable (ok : ∀ b, Done D data F b (A b))
  (tickets : ∀ b, Plot.Ticket (old b) (time b) (B b) (Q b) (A b) (U b) (F b))
  (step : ∀ u < v, Child D (node u) (node (u+1)))
  (live : ∀ u, a < u → u ≤ v → a ∈ old (node u))
include ok tickets step live

/-- Returning the column of a point present at the final chosen bag.
It is still centered conditionally on all other slots. -/
theorem return_soft (atime : a ≤ t) (tv : t ≤ v) (hx : x ∈ D.bag (node v)) :
    (A (node t)).Soft a x := by
  refine Nat.decreasingInduction' (motive := fun u => (A (node u)).Soft a x) ?_ tv ?_
  · intro u uv tu ih
    have e := tickets (node (u+1))
    have keep := e.locked a (live _ (by omega) uv)
    have parent := (ok (node u)).raw.keep _ (child_iff.mpr (step u uv))
    exact (parent.holds a).soft (keep.soft ((e.unchanged a).soft ih))
  · exact ((A (node v)).face_fixed a (by rw [(ok _).raw.face]; exact hx)).soft

/-- At the test station the second point is still outside. At
launch it may already be included. -/
theorem return_need (atime : a ≤ t) (tv : t ≤ v) (named : time (node t) = t)
    (hx : x ∈ D.bag (node v)) (hy : y ∈ D.bag j) (out : ¬ D.Below j (node t)) :
    (U (node a)).Need a (B (node t)) x (locate D (node a) j y) := by
  refine Nat.decreasingInduction' (motive := fun u =>
    (U (node u)).Need a (B (node t)) x (locate D (node u) j y)) ?_ atime ?_
  · intro u ut au ih
    have uv : u < v := ut.trans_le tv
    have keep := (tickets (node (u+1))).locked a (live _ (by omega) uv)
    have parent := (ok (node u)).need_up (step u uv) hy (keep.need ih)
    exact ((tickets (node u)).unchanged a).need parent
  · rw [locate,ite_eq_right out]
    apply (tickets (node t)).test a _ x (return_soft ok tickets step live atime tv hx)
    rw [named,mem_insert]
    exact atime.eq_or_lt.imp_right fun lt => live t lt tv

/-- A completed estimate in the root procedure. -/
theorem root_test (atime : a ≤ t) (tv : t ≤ v) (named : ∀ u ≤ v, time (node u) = u)
    (hx : x ∈ D.bag (node v)) (hy : y ∈ D.bag j) (out : ¬ D.Below j (node t))
    (lip : |H p - H x| ≤ dist p x) (pos : 0 < d) (small : d ≤ T.size)
    (chance : ∀ h0, Prepared dist H h0 C.a →
      ρ ≤ (Q (node a)).chance (Pass h0 C.a (B (node t)) p d)) :
    (F 0).Earn x (some y) (ρ * (d/2) - dist p x) := by
  have need := return_need ok tickets step live atime tv (named t tv) hx hy out
  apply earn_root ok (c := node a) hy
  apply (tickets (node a)).collect _ lip pos small chance
  rwa [named a (atime.trans tv)]

#print axioms return_soft
#print axioms return_need
#print axioms root_test

end Branch
end GNRS.Width
