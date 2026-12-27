import Proofs.Combinatorics.GNRSBendAnnulus

/-!
# Grasping the original radial linkage and concentric cycles

During the initial shifts each branch covers 2p prescribed cells of the
crossed grid. At least one half of that list of cells lies entirely in
one bank. Pulling this half back to the annulus gives p distinct radial
paths and p distinct cycles with their full intersections in the branch.
-/

namespace GNRS.Bend
open SimpleGraph Grid.Route

variable {V : Type*} {G : SimpleGraph V} {n p q : ℕ} {M : Family n}
  {o : Fin n} {f : Bool}

/-- Any list of p marks taken four columns apart is injective. -/
private theorem Bank.four (X : Bank o f q) (b : ℕ) (wide : 4*(p+b) ≤ 2*q) :
    Function.Injective (fun t : Fin p => X.mark (4*(t.val+b)+1)) := by
  have inc : StrictMono (fun t : Fin p => coord o f (X.mark (4*(t.val+b)+1))) := by
    intro i j h
    exact X.inc (by omega) (by omega)
  exact fun _ _ eq => inc.injective (congrArg (coord o f) eq)

namespace Annulus

variable (A : Annulus G M p)

/-- A clique model with the grasping witnesses in the original cells,
before either of the two horizontal contractions. -/
def Grasped : Prop :=
  ∃ B : Fin p → Set V, (∀ i, (G.induce (B i)).Connected) ∧
    (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
    (∀ i j, i ≠ j → Touch G (B i) (B j)) ∧
    ∀ i, ∃ x : Fin p → Fin n, ∃ r : Fin p → ℕ, Function.Injective x ∧ Function.Injective r ∧
      ∀ t, r t ≤ 2*p ∧ A.cell (x t) (r t) ⊆ B i

theorem seam_grasp (S : Seam M o f q) (wide : PairGrid.needed p ≤ q) :
    A.Grasped := by
  have space : 4*(p+p) ≤ 2*q := by
    unfold PairGrid.needed CrossGrid.span at wide
    omega
  let C := (A.pairGrid S).grid (w := CrossGrid.span p) wide
  obtain ⟨B,conn,dis,touch,cells⟩ := C.grasp le_rfl
  refine ⟨B,conn,dis,touch,?_⟩
  intro i
  have useCell (t : ℕ) (ht : t < 2*p) : A.stack S (4*t+1) (t+2*i.val) ⊆ B i :=
    ((A.pairGrid S).sub (c := t) (r := t+2*i.val) le_rfl (by omega)).trans
      (cells i ⟨t,ht⟩)
  by_cases above : 2*i.val ≤ p
  · refine ⟨fun t => S.top.mark (4*(t.val+0)+1),fun t => 2*p-(t.val+2*i.val),
      S.top.four 0 (by omega),?_,?_⟩
    · intro a b eq; dsimp only at eq
      omega
    intro t
    have h := useCell t.val (by omega)
    rw [A.upper S _ (by omega)] at h
    exact ⟨Nat.sub_le _ _,(A.sub S.top _ _).trans h⟩
  refine ⟨fun t => S.bot.mark (4*(t.val+p)+1),fun t => t.val+p+2*i.val-(2*p+1),
    S.bot.four p space,?_,?_⟩
  · intro a b eq; dsimp only at eq
    omega
  intro t
  have h := useCell (t.val+p) (by omega)
  rw [A.lower S _ (by omega)] at h
  exact ⟨by dsimp only; omega,(A.sub S.bot _ _).trans h⟩

theorem nested_grasp (nested : Nested M q) (wide : PairGrid.needed p ≤ q) : A.Grasped := by
  obtain ⟨_,⟨s⟩⟩ := nested.seam
  exact A.seam_grasp s wide

#print axioms seam_grasp
#print axioms nested_grasp

end Annulus
end GNRS.Bend
