import Proofs.Combinatorics.GNRSBendSwap

/-!
# A clique minor grasping a crossed grid

One can prescribe any finite set of desired contacts. Each contact
uses at most p adjacent transpositions, and the next one may start in
the resulting permutation. Before the first contact, move the entire
array by 2p rows and back. This ensures that every branch includes p
specified cells from distinct columns and distinct rows.

This uses more columns than the sharp bound in the flat wall theorem.
The dimensions here are explicit and depend only on the desired order.
-/

namespace GNRS.Bend.CrossGrid
open SimpleGraph Grid.Route

variable {V : Type*} {G : SimpleGraph V} {p w : ℕ} {A : CrossGrid G p w}
  {c : ℕ} {B : Fin p → Set V} {π : Equiv.Perm (Fin p)}

/-- Execute a set of contact requests on any current frontier.
Ignoring diagonal requests lets us use all ordered pairs directly. -/
theorem Front.contacts (F : A.Front c (row π 0) B) (requests : Finset (Fin p × Fin p))
    (room : c + requests.card * contactCost p ≤ w) :
    ∃ d ≤ c + requests.card * contactCost p, ∃ τ C, A.Front d (row τ 0) C ∧
      B ≤ C ∧ ∀ e ∈ requests, e.1 ≠ e.2 → Touch G (C e.1) (C e.2) := by
  induction requests using Finset.induction_on generalizing π c B with
  | empty =>
    exact ⟨c,Nat.le_add_right _ _,π,B,F,le_rfl,fun e h => (Finset.notMem_empty e h).elim⟩
  | @insert e requests fresh ih =>
    rw [Finset.card_insert_of_notMem fresh,Nat.succ_mul] at room ⊢
    obtain ⟨d,bd,τ,C,f,inc,edges⟩ := ih F (by omega)
    by_cases same : e.1 = e.2
    · refine ⟨d,by omega,τ,C,f,inc,?_⟩
      intro a ha ne
      rcases Finset.mem_insert.mp ha with rfl | h
      · exact (ne same).elim
      exact edges a h ne
    obtain ⟨t,bt,σ,D,g,sub,touch⟩ := f.contact same (by omega)
    refine ⟨t,by omega,σ,D,g,inc.trans sub,?_⟩
    intro a ha ne
    rcases Finset.mem_insert.mp ha with rfl | h
    · exact touch
    exact (edges a h ne).mono (sub _) (sub _)

/-- Sufficient last column, with the first column numbered zero. -/
def span (p : ℕ) := 4*p + p*p*contactCost p

/-- The branch sets of a clique model, including 2p cells witnessing
the grasp of each branch on the grid. -/
theorem grasp (A : CrossGrid G p w) (room : span p ≤ w) :
    ∃ B : Fin p → Set V, (∀ i, (G.induce (B i)).Connected) ∧
      (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
      (∀ i j, i ≠ j → Touch G (B i) (B j)) ∧
      ∀ i, ∀ t : Fin (2*p), A.cell t.val (t.val + 2*i.val) ⊆ B i := by
  unfold span at room
  obtain ⟨B,init⟩ := A.start (Equiv.refl _)
  obtain ⟨C,rise,_,cells⟩ := init.raise (show 2*p ≤ 2*p by omega) (by omega)
  obtain ⟨D,low,inc⟩ := rise.lower (by omega) (by omega)
  let all : Finset (Fin p × Fin p) := Finset.univ
  have count : all.card = p*p := by simp [all]
  obtain ⟨_,_,_,E,finish,sub,edges⟩ :=
    low.contacts all (by rw [count]; omega)
  refine ⟨E,finish.conn,finish.dis,fun i j ne => edges (i,j) (Finset.mem_univ _) ne,?_⟩
  intro i t
  have h := (cells i t.val t.isLt.le).trans ((inc i).trans (sub i))
  simpa only [Nat.zero_add,row,Equiv.refl_apply] using h

/-- The usual GNRS minor statement, also for the empty clique. -/
theorem clique (A : CrossGrid G p w) (room : span p ≤ w) :
    Problem.Minor (completeGraph (Fin p)) G := by
  obtain ⟨B,c,d,e,_⟩ := A.grasp room
  exact ⟨B,c,d,fun i j ij => e i j ij.ne⟩

#print axioms Front.contacts
#print axioms grasp
#print axioms clique

end GNRS.Bend.CrossGrid
