import Proofs.Combinatorics.GNRSStripSelect
import Proofs.Combinatorics.GNRSFlatPacked

/-!
# A quiet strip window in a clique-minor-free graph

Both the jump and swapped-connection alternatives now produce
actual minors of the given host. A single deletion set of size at
most twice the jump threshold therefore clears a whole window of
the requested width, including any private reserve for its collar.
-/

noncomputable section
namespace GNRS.Strip.Belt
open SimpleGraph Flat Set

variable {V : Type*} {G : SimpleGraph V} {p w h n k : ℕ}
    {S Z : Set V} (M : Belt G S p w h k) (U : Blocks w n)
    {i : Fin n} {x : ℕ} {v : V}

theorem find (R : Fin n → Set V) (dis : ∀ i j, i ≠ j → Disjoint (R i) (R j))
    (wide : cost p ≤ n) (excluded : ¬ Problem.Minor (completeGraph (Fin p)) G) :
    ∃ (Z : Finset V) (i : Fin n), Z.card ≤ 2*Mesh.jumpCost p ∧
      Disjoint (R i) (Z : Set V) ∧ M.Quiet U Z i := by
  apply M.find_of_sparse U R dis wide excluded
  intro l hl P packed
  exact lt_of_not_ge (fun a => excluded ((M.aligned U hl).clique packed a))

/-- Only central marks in the first buffer occur in the domain. -/
lemma dom_mark (vdom : v ∈ domain G S Z (M.layers U) i) (mark : v ∈ M.marks) :
    ∃ x, U.left i - 1 ≤ x ∧ x ≤ U.right i + 1 ∧ v ∈ M.cell x k := by
  obtain ⟨x,hx,y,hy,m,a,b,_⟩ := domain_mark vdom mark
  have eq : y = k := by
    by_contra ne
    exact Set.disjoint_left.mp (M.outside hx hy ne) (domain_sub _ _ _ _ _ vdom).1 m
  subst y
  exact ⟨x,by omega,b,m⟩

lemma cells (a : U.left i - 1 ≤ x) (b : x ≤ U.right i + 1) :
    M.cell x k ⊆ (M.layers U).zone 1 i := by
  have := U.stop i
  have dn := M.below
  exact fun _ m => ⟨x,by omega,k,by omega,m,by omega,b,by omega,by omega⟩

lemma dom_cell (q : M.Quiet U Z i)
    (a : U.left i - 1 ≤ x) (b : x ≤ U.right i + 1) : M.cell x k ⊆ domain G S Z (M.layers U) i :=
  fun _ m => domain_of_mem q.clean (M.inside (by have := U.stop i; omega) m) (M.cells U a b m)

lemma core_cell (a : U.left i ≤ x) (b : x ≤ U.right i) :
    M.cell x k ⊆ (M.layers U).zone 0 i := by
  have := U.stop i
  have dn := M.below
  exact fun _ m => ⟨x,by omega,k,by omega,m,a,b,by omega,by omega⟩

#print axioms find
#print axioms dom_mark
#print axioms cells
#print axioms dom_cell
#print axioms core_cell
end GNRS.Strip.Belt
