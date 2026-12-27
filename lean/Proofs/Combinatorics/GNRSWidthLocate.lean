import Proofs.Combinatorics.GNRSWidthTicket

/-!
# Entering the branch of the comparison point

The point is read at a specified bag occurrence. While that
bag lies outside the current subtree use a single-column test.
At the first parent containing the occurrence, independence at the
fork gives a pair test. The same argument applies before and after
averaging at the launch, in either order along the path.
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
  {C : Setup k m r M β γ} {T : Room H} {K : Type} {P Q : Plot K C T}
  {F : Fin (n+1) → Plot K C T}


variable {localData : Fin (n+1) → Plot K C T → Plot K C T → Prop}

variable {A : Fin (n+1) → Plot K C T} {x y : V} {i : K} {W : Set V} {g : ℝ}


/-- Read the comparison point exactly when its bag is present. -/
def locate (D : Decomposition G n) (b j : Fin (n+1)) (y : V) :=
  if D.Below j b then some y else none

theorem Done.earn_up (ok : Done D localData F b P) (step : Child D b c)
    (hy : y ∈ D.bag j) (h : (F c).Earn x (locate D c j y) g) :
    P.Earn x (locate D b j y) g := by
  have keep := (ok.raw.keep c (child_iff.mpr step)).earn
  by_cases hc : D.Below j c
  · have hb : D.Below j b := ReflTransGen.tail hc step
    rw [locate,ite_eq_left hc] at h
    rw [locate,ite_eq_left hb]
    exact keep h
  rw [locate,ite_eq_right hc] at h
  by_cases hb : D.Below j b
  · rw [locate,ite_eq_left hb]
    exact (ok.raw.cross c (child_iff.mpr step) j (seen_all.mpr hb) hc y hy).earn h
  rw [locate,ite_eq_right hb]
  exact keep h


theorem Done.need_up (ok : Done D localData F b P) (step : Child D b c)
    (hy : y ∈ D.bag j) (h : (F c).Need i W x (locate D c j y)) :
    P.Need i W x (locate D b j y) := by
  have keep := ((ok.raw.keep c (child_iff.mpr step)).holds i).need
  by_cases hc : D.Below j c
  · have hb : D.Below j b := ReflTransGen.tail hc step
    rw [locate,ite_eq_left hc] at h
    rw [locate,ite_eq_left hb]
    exact keep h
  rw [locate,ite_eq_right hc] at h
  by_cases hb : D.Below j b
  · rw [locate,ite_eq_left hb]
    exact (ok.raw.cross c (child_iff.mpr step) j (seen_all.mpr hb) hc y hy).need h
  rw [locate,ite_eq_right hb]
  exact keep h

theorem earn_root (ok : ∀ b, Done D localData F b (A b)) (hy : y ∈ D.bag j)
    (h : (F c).Earn x (locate D c j y) g) : (F 0).Earn x (some y) g := by
  have go (b : Fin (n+1)) (up : D.Below c b) : (F b).Earn x (locate D b j y) g := by
    induction up with
    | refl => exact h
    | @tail d e _ step ih => exact (ok e).pass.earn ((ok e).earn_up step hy ih)
  simpa only [locate,ite_eq_left (D.below_root j)] using go 0 (D.below_root c)

#print axioms locate
#print axioms Done.earn_up
#print axioms Done.need_up
#print axioms earn_root

end Branch
end GNRS.Width
