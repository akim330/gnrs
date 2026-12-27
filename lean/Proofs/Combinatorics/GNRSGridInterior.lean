module

public import Proofs.Combinatorics.GNRSGridPassage

/-!
# Passages between disjoint paths

Choose a shortest path between the two terminal sets inside the
given support. Every later visit to the starting set would permit
erasing a nonempty prefix, and every early visit to the ending set
would permit erasing a nonempty suffix. Remove the endpoints too.
When the sets do not touch, at least one vertex remains.
-/

@[expose] public section

namespace GNRS.Grid
open SimpleGraph
variable {V ι : Type*} {G : SimpleGraph V} {S T C : Set V} {x y : V}

/-- Retain a single contact with each terminal set. The new path
can be much shorter but never leaves the given support. -/
private lemma trim (p : Passage G Set.univ S T C) :
    ∃ x ∈ S, ∃ y ∈ T, ∃ q : G.Walk x y, q.IsPath ∧ (∀ z ∈ q.support, z ∈ C) ∧
      (∀ z ∈ q.support, z ∈ S → z = x) ∧ ∀ z ∈ q.support, z ∈ T → z = y := by
  classical
  obtain ⟨_,a,ha,b,hb,w,path,eq⟩ := p
  let ok (n : ℕ) := ∃ x ∈ S, ∃ y ∈ T, ∃ q : G.Walk x y,
    q.IsPath ∧ (∀ z ∈ q.support, z ∈ C) ∧ q.length = n
  have init : ∃ n, ok n :=
    ⟨_,a,ha,b,hb,w,path,fun _ hz => by rw [eq]; exact hz,rfl⟩
  obtain ⟨x,hx,y,hy,q,simple,sub,hq⟩ := Nat.find_spec init
  refine ⟨x,hx,y,hy,q,simple,sub,?_,?_⟩
  · intro z hz hs
    by_contra ne
    apply Nat.find_min init ((Walk.length_dropUntil_lt_length hz ne).trans_eq hq)
    exact ⟨z,hs,y,hy,q.dropUntil z hz,simple.dropUntil hz,
      fun _ h => sub _ (q.support_dropUntil_subset_support hz h),rfl⟩
  intro z hz ht
  by_contra ne
  apply Nat.find_min init ((Walk.length_takeUntil_lt_length hz ne).trans_eq hq)
  exact ⟨x,hx,z,ht,q.takeUntil z hz,simple.takeUntil hz,
    fun _ h => sub _ (q.support_takeUntil_subset_support hz h),rfl⟩

/-- Remove the first vertex of a nontrivial path. Simplicity ensures
that the removed vertex occurs nowhere in the remaining support. -/
private lemma strip_first {p : G.Walk x y} (hp : p.IsPath) (ne : x ≠ y) :
    ∃ a, ∃ q : G.Walk a y, G.Adj x a ∧ q.IsPath ∧
      ∀ z ∈ q.support, z ∈ p.support ∧ z ≠ x := by
  cases p with
  | nil => exact (ne rfl).elim
  | cons edge q =>
    obtain ⟨path,miss⟩ := (Walk.cons_isPath_iff edge q).mp hp
    refine ⟨_,q,edge,path,fun z hz => ⟨?_,fun eq => miss (eq ▸ hz)⟩⟩
    rw [Walk.support_cons]
    exact List.mem_cons_of_mem _ hz

/-- Between disjoint nonadjacent terminal sets the interior is a
passage outside the whole family, provided the original support
misses the other members. A path of two edges leaves one vertex. -/
lemma Passage.interior {P : ι → Set V} {i j : ι}
    (p : Passage G Set.univ (P i) (P j) C)
    (apart : ∀ a b, a ≠ b → Disjoint (P a) (P b)) (ne : i ≠ j)
    (avoid : ∀ l, l ≠ i → l ≠ j → Disjoint C (P l)) (far : ¬ Touch G (P i) (P j)) :
    ∃ U ⊆ C, Passage G (Outside P) (Near G (P i)) (Near G (P j)) U := by
  obtain ⟨x,hx,y,hy,q,path,sub,left,right⟩ := trim p
  have xy : x ≠ y := fun eq => Set.disjoint_left.mp (apart i j ne) hx (eq.symm ▸ hy)
  obtain ⟨a,t,xa,tail,first⟩ := strip_first path xy
  have ya : y ≠ a := fun eq => far ⟨x,hx,a,eq ▸ hy,xa⟩
  obtain ⟨b,r,yb,simple,last⟩ := strip_first tail.reverse ya
  have inside (z : V) (hz : z ∈ r.support) : z ∈ q.support ∧ z ≠ x ∧ z ≠ y := by
    obtain ⟨ht,ny⟩ := last z hz
    rw [Walk.support_reverse,List.mem_reverse] at ht
    exact ⟨(first z ht).1,(first z ht).2,ny⟩
  have keep : {z | z ∈ r.support} ⊆ C := fun z hz => sub z (inside z hz).1
  refine ⟨_,keep,?_,a,⟨x,hx,xa⟩,b,⟨y,hy,yb⟩,r.reverse,simple.reverse,?_⟩
  · intro z hz l hl
    obtain ⟨hq,nx,ny⟩ := inside z hz
    by_cases li : l = i
    · exact nx (left z hq (li ▸ hl))
    by_cases lj : l = j
    · exact ny (right z hq (lj ▸ hl))
    exact Set.disjoint_left.mp (avoid l li lj) (keep hz) hl
  · simp only [Walk.support_reverse,List.mem_reverse]
end GNRS.Grid
