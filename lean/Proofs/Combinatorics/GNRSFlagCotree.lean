import Proofs.Combinatorics.GNRSFlagSwitch
import Proofs.Combinatorics.GNRSVortexJoinList

/-!
# The single boundary of a tree and a cotree complement

At every cotree step the crossed edge was between distinct dual
classes. The exact switch lemma proves that the boundary count
drops too. At the end there is only one boundary.
-/

noncomputable section
open scoped Classical
namespace GNRS.Vortex.FlagMap

variable {W I : Type*} {G : SimpleGraph W} (D : FlagMap G I)
  {R S : Set (Sym2 W)} {i j : I}

/-- With all edges present the boundary moves are exactly face
moves with no extra crossings. -/
lemma boundary_full : Nat.card (D.boundary G.edgeSet) = Nat.card (D.faces ∅) := by
  have h : D.Around G.edgeSet = D.Step ∅ := by
    funext x y
    unfold Around Step
    rw [D.mate_in (D.edge_mem x)]
    simp
  unfold boundary faces
  rw [h]

/-- If only the edges of S have been removed, the two flags of
every remaining boundary step are in the same dual class. -/
lemma same_face (h : D.place (G.edgeSet \ S) i = D.place (G.edgeSet \ S) j) :
    D.dual S i j := by
  apply D.face_eq.mp
  apply D.place_constant (D.face S) _ _ h
  · intro x
    by_cases hx : D.edge x ∈ S
    · rw [D.mate_out (R := G.edgeSet \ S) (i := x) (fun he => he.2 hx)]
      exact (D.face_eq.mpr (D.dual_b hx)).symm
    · rw [D.mate_in (R := G.edgeSet \ S) (i := x) ⟨D.edge_mem _,hx⟩]
      exact (D.face_eq.mpr (D.dual_a x)).symm
  · exact fun x => (D.face_eq.mpr (D.dual_c x)).symm

variable [Finite I]

lemma drop_of_join (h : ¬ D.dual S i (D.b i)) :
    Nat.card (D.boundary (G.edgeSet \ S)) =
      Nat.card (D.boundary (G.edgeSet \ insert (D.edge i) S)) + 1 := by
  have hin : D.edge i ∈ G.edgeSet \ S := ⟨D.edge_mem _,fun he => h (D.dual_b he)⟩
  have eq : G.edgeSet \ insert (D.edge i) S = (G.edgeSet \ S) \ {D.edge i} := by
    ext x
    simp only [Set.mem_sdiff,Set.mem_insert_iff,Set.mem_singleton_iff]
    tauto
  rw [eq]
  apply (D.remove_switch hin).merge
  rw [D.mate_out (R := (G.edgeSet \ S) \ {D.edge i}) (i := i) (fun he => he.2 rfl)]
  exact fun e => h (D.same_face e.symm)

variable [Finite W]

lemma joins_count {L : List I} (h : D.Joins S L) :
    Nat.card (D.boundary (G.edgeSet \ (S ∪ D.selected L))) + (D.selected L).ncard =
      Nat.card (D.boundary (G.edgeSet \ S)) := by
  induction h with
  | nil => simp
  | @cons S i L hn h ih =>
    rw [D.selected_step, D.selected_cons, Set.ncard_insert_of_notMem h.fresh,
      ← add_assoc, ih, D.drop_of_join hn]

/-- The complement of a dual spanning tree has a single boundary
component, even for a nonorientable map. -/
theorem single_boundary [Nonempty I] {L : List I}
    (sub : R ⊆ G.edgeSet) (joins : D.Joins ∅ L) (sel : D.selected L = G.edgeSet \ R)
    (all : ∀ i j, D.dual (D.selected L) i j) :
    Nat.card (D.boundary R) = 1 := by
  have h := D.joins_count joins
  have k := joins.count
  rw [Set.empty_union, D.single all] at k
  rw [Set.empty_union, Set.sdiff_empty, D.boundary_full, sel, Set.sdiff_sdiff_cancel_left sub] at h
  rw [sel] at k
  omega

#print axioms boundary_full
#print axioms same_face
#print axioms drop_of_join
#print axioms joins_count
#print axioms single_boundary

end GNRS.Vortex.FlagMap
