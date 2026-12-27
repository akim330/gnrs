import Proofs.Combinatorics.GNRSVortexMerge

/-!
# Ordered lists of face mergers

A list of crossing flags witnesses a dual forest when each successive
edge joins two distinct current classes. The primal representatives
are then all different and avoid any edges already crossed. The
quotient count drops by precisely the number of representatives.
-/

noncomputable section
open scoped Classical
namespace GNRS.Vortex.FlagMap
open SimpleGraph

variable {W I : Type*} {G : SimpleGraph W} (D : FlagMap G I)

/-- Primal representatives of an ordered list of dual edges. -/
def selected (L : List I) : Set (Sym2 W) := D.edge '' (L.toFinset : Set I)

@[simp] lemma selected_nil : D.selected [] = ∅ := by simp [selected]

@[simp] lemma selected_cons (i : I) (L : List I) :
    D.selected (i :: L) = insert (D.edge i) (D.selected L) := by
  simp [selected]

lemma mem_selected {L : List I} {e : Sym2 W} : e ∈ D.selected L ↔ e ∈ L.map D.edge := by
  simp [selected]

lemma selected_step (S : Set (Sym2 W)) (i : I) (L : List I) :
    S ∪ D.selected (i :: L) = insert (D.edge i) S ∪ D.selected L := by
  rw [D.selected_cons]
  ext x
  simp only [Set.mem_union, Set.mem_insert_iff]
  tauto

namespace Joins

variable {D} {S : Set (Sym2 W)} {L : List I}

lemma disjoint (h : D.Joins S L) : Disjoint S (D.selected L) := by
  induction h with
  | nil => simp
  | @cons S i L hn _ ih =>
    rw [D.selected_cons]
    apply Set.disjoint_left.mpr
    intro x hx he
    rcases he with rfl | he
    · exact hn (D.dual_b hx)
    · exact Set.disjoint_left.mp ih (Set.mem_insert_of_mem _ hx) he

lemma fresh {i : I} (h : D.Joins (insert (D.edge i) S) L) : D.edge i ∉ D.selected L :=
  Set.disjoint_left.mp h.disjoint (Set.mem_insert _ _)

theorem nodup (h : D.Joins S L) : (L.map D.edge).Nodup := by
  induction h with
  | nil => simp
  | cons _ h ih =>
    rw [List.map_cons, List.nodup_cons]
    exact ⟨fun he => h.fresh (D.mem_selected.mpr he), ih⟩

theorem count [Finite I] [Finite W] (h : D.Joins S L) :
    Nat.card (D.faces (S ∪ D.selected L)) + (D.selected L).ncard = Nat.card (D.faces S) := by
  induction h with
  | nil => simp
  | @cons S i L hn h ih =>
    rw [D.selected_step, D.selected_cons, Set.ncard_insert_of_notMem h.fresh,
      ← add_assoc, ih, D.dual_join_count hn]

#print axioms selected_nil
#print axioms selected_cons
#print axioms mem_selected
#print axioms selected_step
#print axioms disjoint
#print axioms fresh
#print axioms nodup
#print axioms count

end Joins
end GNRS.Vortex.FlagMap
