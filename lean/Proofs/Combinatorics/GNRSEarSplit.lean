import Proofs.Combinatorics.GNRSEarLadder

/-!
# Cutting a ladder at a specified bar

Split the first bank just before the selected left endpoint and
the second bank just after the selected right endpoint. The paths
on either side form ladders on the corresponding pairs of arcs.
-/

noncomputable section
namespace GNRS.Ear
open SimpleGraph Disc Set List

variable {V : Type*} {G : SimpleGraph V} {S R : Set V}
    {A B C D L : List V} {x y : V} {n m : ℕ}

lemma pair_excludes (nd : L.Nodup) (order : [x,y] <+ L) : ¬ [y,x] <+ L := by
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp (order.subset (by simp : x ∈ [x,y]))
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp (order.subset (by simp : y ∈ [_,y]))
  rw [pair_indices nd]
  exact not_lt.mpr (pair_indices nd |>.mp order |>.le)

lemma pair_restrict (nd : L.Nodup) (sub : A <+ L) (hx : x ∈ A) (hy : y ∈ A)
    (order : [x,y] <+ L) : [x,y] <+ A := by
  have ne : x ≠ y := by rintro rfl; exact pair_excludes nd order order
  exact (pair_or hx hy ne).resolve_right fun h => pair_excludes nd order (h.trans sub)

lemma before_split (nd : (A ++ y :: B).Nodup) (order : [x,y] <+ A ++ y :: B) :
    x ∈ A := by
  have m : x ∈ A ++ y :: B := order.subset (by simp)
  rcases List.mem_append.mp m with h | h
  · exact h
  rcases List.mem_cons.mp h with rfl | h
  · exact (pair_excludes nd order order).elim
  exact (pair_excludes nd order (List.sublist_append_of_sublist_right
    ((List.singleton_sublist.mpr h).cons_cons y))).elim

lemma after_split (nd : (A ++ x :: B).Nodup) (order : [x,y] <+ A ++ x :: B) :
    y ∈ B := by
  have m : y ∈ A ++ x :: B := order.subset (by simp)
  rcases List.mem_append.mp m with h | h
  · exact (pair_excludes nd order
      ((List.singleton_sublist.mpr h).append (List.singleton_sublist.mpr List.mem_cons_self))).elim
  rcases List.mem_cons.mp h with rfl | h
  · exact (pair_excludes nd order order).elim
  exact h

namespace Ladder

/-- Restrict the index set and the two bank lists at the same time. -/
def restrict (s : Ladder G S R A B n) (na : A.Nodup) (nb : B.Nodup)
    (ac : C <+ A) (bd : D <+ B) (e : Fin m → Fin n) (mono : StrictMono e)
    (le : ∀ i, s.x (e i) ∈ C) (ri : ∀ i, s.y (e i) ∈ D) : Ladder G S R C D m where
  x i := s.x (e i)
  y i := s.y (e i)
  bar i := s.bar (e i)
  path i := s.path (e i)
  apart i j ne := s.apart (e i) (e j) (fun h => ne (mono.injective h))
  left := le
  right := ri
  asc i j lt := pair_restrict na ac (le i) (le j) (s.asc _ _ (mono lt))
  desc i j lt := pair_restrict nb bd (ri j) (ri i) (s.desc _ _ (mono lt))

theorem cut (s : Ladder G S R A B (m+n)) (na : A.Nodup) (nb : B.Nodup) (hn : 0 < n) :
    ∃ A₁ A₂ B₂ B₁, A = A₁ ++ A₂ ∧ B = B₂ ++ B₁ ∧
      ∃ (l : Ladder G S R A₁ B₁ m) (r : Ladder G S R A₂ B₂ n),
        l.tracks ⊆ s.tracks ∧ r.tracks ⊆ s.tracks ∧ Disjoint l.tracks r.tracks := by
  let t : Fin (m+n) := ⟨m,by omega⟩
  obtain ⟨A₁,C,ae⟩ := List.append_of_mem (s.left t)
  obtain ⟨D,B₁,be⟩ := List.append_of_mem (s.right t)
  let A₂ := s.x t :: C
  let B₂ := D ++ [s.y t]
  have be' : B = B₂ ++ B₁ := by simp [B₂,be]
  let lo : Fin m → Fin (m+n) := fun i => ⟨i.val,by omega⟩
  let hi : Fin n → Fin (m+n) := fun i => ⟨m+i.val,by omega⟩
  have ml : StrictMono lo := fun _ _ h => h
  have mh : StrictMono hi := fun _ _ h => Nat.add_lt_add_left h _
  have before (i) : lo i < t := i.isLt
  have later (i) : t ≤ hi i := Nat.le_add_right _ _
  have x₁ (i) : s.x (lo i) ∈ A₁ :=
    before_split (ae ▸ na) (ae ▸ s.asc _ _ (before i))
  have y₁ (i) : s.y (lo i) ∈ B₁ :=
    after_split (be ▸ nb) (be ▸ s.desc _ _ (before i))
  have x₂ (i) : s.x (hi i) ∈ A₂ := by
    rcases (later i).eq_or_lt with eq|lt
    · rw [← eq]; exact List.mem_cons_self
    exact List.mem_cons_of_mem _ (after_split (ae ▸ na) (ae ▸ s.asc _ _ lt))
  have y₂ (i) : s.y (hi i) ∈ B₂ := by
    rcases (later i).eq_or_lt with eq|lt
    · rw [← eq]; exact List.mem_append_right _ List.mem_cons_self
    exact List.mem_append_left _ (before_split (be ▸ nb) (be ▸ s.desc _ _ lt))
  let l := s.restrict na nb (by rw [ae]; exact List.sublist_append_left ..)
    (by rw [be']; exact List.sublist_append_right ..) lo ml x₁ y₁
  let r := s.restrict na nb (by rw [ae]; exact List.sublist_append_right ..)
    (by rw [be']; exact List.sublist_append_left ..) hi mh x₂ y₂
  refine ⟨A₁,A₂,B₂,B₁,ae,be',l,r,Set.iUnion_subset (fun i => s.support (lo i)),
    Set.iUnion_subset (fun i => s.support (hi i)),Set.disjoint_left.mpr ?_⟩
  intro x hx hy
  obtain ⟨i,u⟩ := Set.mem_iUnion.mp hx
  obtain ⟨j,v⟩ := Set.mem_iUnion.mp hy
  exact Set.disjoint_left.mp (s.apart _ _ ((before i).trans_le (later j)).ne) u v

end Ladder

#print axioms pair_excludes
#print axioms pair_restrict
#print axioms before_split
#print axioms after_split
#print axioms Ladder.restrict
#print axioms Ladder.cut
end GNRS.Ear
