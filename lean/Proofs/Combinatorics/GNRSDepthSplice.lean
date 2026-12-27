import Proofs.Combinatorics.GNRSDepthTwinSeam

/-!
# Simplicity of the new perimeters after a strip surgery

An original vertex can occur at most once on each side of the
gluing. If it occurs on both sides, at least one occurrence is
consumed at a seam. Counting positions works for twisted and
untwisted gluings alike, even with empty interiors of the paths.
-/

noncomputable section
open scoped Classical
namespace GNRS.Depth
open SimpleGraph Vortex

universe u
variable {V : Type u}

open Disc List
variable {L M N A B C D U O : List V} {x y a b c r : V}

variable {P Q X Y : List V} {R R' H F : Set (List V)} {S T : Set V}
  {G : SimpleGraph V} {d : ℕ}

namespace Strip
variable {E J K : V → V → Prop}

theorem listed (B : Surface S R d) (m : L ∈ R) (len : 2 ≤ L.length) : nodes L ⊆ S := by
  intro x hx
  obtain ⟨y,e⟩ := Next.out len (mem_nodes.mp hx)
  exact B.first (B.listed ⟨L,m,.inl e⟩)

theorem length_four : 3 ≤ (four a U b M c O r N).length := by simp [four]; omega

theorem Separate.nd (h : Separate L M) : (L ++ M).Nodup :=
  List.nodup_append'.mpr ⟨h.first,h.second,fun _ u v => Set.disjoint_left.mp h.apart u v⟩

theorem Separate.of_nd (h : (L ++ M).Nodup) (len : 3 ≤ L.length) (long : 3 ≤ M.length) :
    Separate L M := by
  obtain ⟨a,b,u⟩ := List.nodup_append'.mp h
  exact ⟨a,b,len,long,Set.disjoint_left.mpr (fun _ x y => u x y)⟩

/-- Count the vertices used on both banks only once. -/
theorem splice (old : L.Nodup) (incoming : M.Nodup)
    (left : nodes L ⊆ S) (right : nodes M ⊆ T)
    (both : S ∩ T = nodes A ∪ nodes C)
    (pay : ∀ x : V, count x Q + (count x A + count x C) ≤ count x L + count x M) :
    Q.Nodup := by
  apply List.nodup_iff_count_le_one.mpr
  intro x
  have o := List.nodup_iff_count_le_one.mp old x
  have n := List.nodup_iff_count_le_one.mp incoming x
  have := pay x
  by_cases l : 0 < count x L
  · by_cases m : 0 < count x M
    · have shared : x ∈ S ∩ T :=
        ⟨left (List.count_pos_iff.mp l),right (List.count_pos_iff.mp m)⟩
      rcases both.subset shared with h | h
      · have : 0 < count x A := List.count_pos_iff.mpr h
        omega
      have : 0 < count x C := List.count_pos_iff.mpr h
      omega
    omega
  omega

/-- An untwisted band on one hole leaves two simple cycles. -/
theorem split_simple (old : (four a U b M c O r N).Nodup)
    (disk : (four a U b X c O r Y).Nodup)
    (left : nodes (four a U b M c O r N) ⊆ S)
    (right : nodes (four a U b X c O r Y) ⊆ T)
    (both : S ∩ T = nodes (segment a U b) ∪ nodes (segment c O r))
    (first : 0 < M.length + X.length) (second : 0 < N.length + Y.length) :
    Separate (two b M c X.reverse) (two r N a Y.reverse) := by
  apply Separate.of_nd _ (by simp [two]; omega) (by simp [two]; omega)
  apply splice old disk left right both
  intro x
  simp only [four,two,segment,count_cons,count_append,count_reverse,count_nil]
  omega

/-- A half twist on one hole preserves a single simple perimeter. -/
theorem twist_simple (old : (four a U b M c O r N).Nodup)
    (disk : (four a U b X r O.reverse c Y).Nodup)
    (left : nodes (four a U b M c O r N) ⊆ S)
    (right : nodes (four a U b X r O.reverse c Y) ⊆ T)
    (both : S ∩ T = nodes (segment a U b) ∪ nodes (segment c O r)) :
    (four b M c Y a N.reverse r X.reverse).Nodup := by
  apply splice old disk left right both
  intro x
  simp only [four,segment,count_cons,count_append,count_reverse,count_nil]
  omega

/-- Joining separate holes leaves just one simple perimeter. -/
theorem join_simple (old : Separate (two a U b M) (two c O r N))
    (disk : (four a U b X c O r Y).Nodup)
    (left : nodes (two a U b M) ⊆ S) (other : nodes (two c O r N) ⊆ S)
    (right : nodes (four a U b X c O r Y) ⊆ T)
    (both : S ∩ T = nodes (segment a U b) ∪ nodes (segment c O r)) :
    (four b M a Y.reverse r N c X.reverse).Nodup := by
  apply splice old.nd disk _ right both
  · intro x
    simp only [four,two,segment,count_cons,count_append,count_reverse,count_nil]
    omega
  rw [nodes_append]
  exact Set.union_subset left other

#print axioms listed
#print axioms length_four
#print axioms Separate.nd
#print axioms Separate.of_nd
#print axioms splice
#print axioms split_simple
#print axioms twist_simple
#print axioms join_simple

end Strip
end GNRS.Depth
