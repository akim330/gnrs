module

public import Proofs.Combinatorics.GNRSDepthAssignment

/-!
# The low-connectivity outcome after opening two holes

If no k disjoint paths link the two new perimeters, Menger's
theorem supplies fewer than k exceptional vertices. Assign the
two open sides to different cells and keep the boundary vertices
of the separator as isolated ports in their proper orders.
-/

@[expose] public section

noncomputable section
open scoped Classical
namespace GNRS.Depth
open SimpleGraph Vortex

universe u
variable {V : Type u}

open Disc
variable {S T S' K C E Y Z : Set V}
  {R R' R'' H : Set (List V)} {D : Set (List V)}
  {G F P : SimpleGraph V} {d e g n k : ℕ} {L M : List V} {x y : V}
namespace Surface

namespace Assignment

theorem cut {A B : Set V} (w : Window S K {L,M} H)
    (sep : Strip.Separate L M) (h : Grid.Separation G A B)
    (l : nodes L ⊆ A) (r : nodes M ⊆ B) :
    Assignment S K G (both L M) (K ∩ (A ∩ B))
      (both ((K ∩ (A \ B)) ∪ nodes L) ((K ∩ (B \ A)) ∪ nodes M)) := by
  have meet := w.meet.trans exposed_two
  have left : nodes L ⊆ S ∩ K := Set.subset_union_left.trans meet.superset
  have right : nodes M ⊆ S ∩ K := Set.subset_union_right.trans meet.superset
  have where_is (x : V) (hx : x ∈ K \ (K ∩ (A ∩ B))) : x ∈ A \ B ∨ x ∈ B \ A := by
    have both : x ∈ A ∪ B := h.cover.superset (Set.mem_univ _)
    exact both.elim (fun a => .inl ⟨a,fun b => hx.2 ⟨hx.1,a,b⟩⟩)
      (fun b => .inr ⟨b,fun a => hx.2 ⟨hx.1,a,b⟩⟩)
  refine binary sep Set.inter_subset_left
    (Set.union_subset Set.inter_subset_left (left.trans Set.inter_subset_right))
    (Set.union_subset Set.inter_subset_left (right.trans Set.inter_subset_right)) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    exact (where_is x hx).imp (fun m => .inl ⟨hx.1,m⟩) (fun m => .inl ⟨hx.1,m⟩)
  · rw [Set.disjoint_left]
    rintro x (a|a) (b|b)
    · exact a.2.2 b.2.1
    · exact a.2.2 (r b)
    · exact b.2.2 (l a)
    exact Set.disjoint_left.mp sep.apart a b
  · ext x
    constructor
    · rintro ⟨m,a|a⟩
      · exact (meet.subset ⟨m,a.1⟩).resolve_right (fun e => a.2.2 (r e))
      exact a
    exact fun m => ⟨(left m).1,.inr m⟩
  · ext x
    constructor
    · rintro ⟨m,b|b⟩
      · exact (meet.subset ⟨m,b.1⟩).resolve_left (fun e => b.2.2 (l e))
      exact b
    exact fun m => ⟨(right m).1,.inr m⟩
  intro x hx y hy e
  rcases where_is x hx with a|a <;> rcases where_is y hy with b|b
  · exact .inl ⟨.inl ⟨hx.1,a⟩,.inl ⟨hy.1,b⟩⟩
  · exact (h.apart x a y b e).elim
  · exact (h.apart y b x a e.symm).elim
  exact .inr ⟨.inl ⟨hx.1,a⟩,.inl ⟨hy.1,b⟩⟩

theorem low [Finite V] (w : Window S K {L,M} H)
    (sep : Strip.Separate L M)
    (few : ¬ Grid.Linkage G (nodes L) (nodes M) k) :
    ∃ Y block, Y.ncard < k ∧ Assignment S K G (both L M) Y block := by
  let _ := Fintype.ofFinite V
  have smaller : ∃ A B, Grid.Separation G A B ∧ nodes L ⊆ A ∧ nodes M ⊆ B ∧
      (A ∩ B).ncard < k := by
    by_contra! none
    exact few (Grid.menger (fun A B h l r => none A B h l r))
  obtain ⟨A,B,h,l,r,count⟩ := smaller
  exact ⟨_,_,lt_of_le_of_lt (Set.ncard_le_ncard Set.inter_subset_right) count,cut w sep h l r⟩

end Assignment
end Surface
end GNRS.Depth
