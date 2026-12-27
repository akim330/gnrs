module

public import Proofs.Combinatorics.GNRSTilesSplitAt

/-!
# A stable cut avoiding every unselected ladder bar

Protect the union of the other bars during stable-path selection.
Each connected reserve reaches its own upper pin, which is on one
of the open complementary arcs. Thus protecting arbitrarily many
bars does not change the access condition after the cut.
-/

@[expose] public section

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph List Disc Set
open GNRS.Strip (Corners)

universe u
variable {V : Type u} {G H : SimpleGraph V}
  {L M N W U O X Y P Q U₀ U₁ U₂ O₀ O₁ O₂ : List V} {a b c x y z w : V}
  {S T A B C D K F : Set V} {d : Corners V}
  {l r i j t : ℕ} {pin : Bool → ℕ → V} {bar : ℕ → Set V}

namespace Ladder
variable (R : Ladder G S d l r pin bar)
include R

theorem protected_cut [Finite V] (li : l < i) (ir : i < r)
    (rot : d.rim ~r (pin true i :: (W ++ pin false i :: O))) (nw : W ≠ []) (no : O ≠ []) :
    ∃ M, Slice G S (pin true i) (pin false i) W O
      (Depth.segment (pin true i) M (pin false i)) ∧
      ∀ t, l < t → t < r → t ≠ i →
        Disjoint (nodes (Depth.segment (pin true i) M (pin false i))) (bar t) := by
  let E := {x | ∃ t, l < t ∧ t < r ∧ t ≠ i ∧ x ∈ bar t}
  have keep (t) (lt : l < t) (tr : t < r) (ne : t ≠ i) : bar t ⊆ E :=
    fun _ m => ⟨t,lt,tr,ne,m⟩
  have sub : E ⊆ S := by
    rintro x ⟨t,lt,tr,_,h⟩
    exact (R.thread _ lt tr).sub h
  have away : Disjoint E (bar i) := by
    apply Set.disjoint_left.mpr
    rintro x ⟨t,lt,tr,ne,h⟩
    exact Set.disjoint_left.mp (R.distinct lt tr li ir ne) h
  have chord := R.thread _ li ir
  have frames := R.frame.rotate rot
  have guide : Disc.Access G E (nodes W ∪ nodes O) := by
    rintro x ⟨t,lt,tr,ne,h⟩
    have line := R.thread _ lt tr
    have s := keep t lt tr ne
    refine ⟨pin true t,?_,Via.along line.conn s h line.left⟩
    have m := rot.mem_iff.mp (mem_nodes.mp line.first)
    simp only [List.mem_cons,List.mem_append] at m
    rcases m with eq|k|eq|k
    · exact (Set.disjoint_left.mp away (s line.left) (eq.symm ▸ chord.left)).elim
    · exact .inl k
    · exact (Set.disjoint_left.mp away (s line.left) (eq.symm ▸ chord.right)).elim
    exact .inr k
  have start : Via G (S \ (nodes W ∪ nodes O ∪ E)) (pin true i) (pin false i) := by
    refine Via.along chord.conn ?_ chord.left chord.right
    intro v hv
    refine ⟨chord.sub hv,?_⟩
    rintro (m|e)
    · have old : v ∈ nodes d.rim := by
        rw [rotated_nodes rot]
        exact List.mem_cons_of_mem _ (List.mem_append.mpr (m.imp_right (List.mem_cons_of_mem _)))
      have diff := GNRS.Strip.terminal_off frames.nd m
      exact (chord.ends _ hv old).elim diff.1 diff.2
    exact Set.disjoint_left.mp away e hv
  obtain ⟨P,s,clear⟩ := GNRS.Strip.cut frames nw no sub guide start
  obtain ⟨M,rfl⟩ := path_form s.chord.first s.chord.last chord.ne
  exact ⟨M,s,fun t lt tr ne => clear.mono_right (keep t lt tr ne)⟩

end Ladder
end GNRS.Tiles
