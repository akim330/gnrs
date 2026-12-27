import Proofs.Combinatorics.GNRSEarPlanar

/-!
# A nested ladder of private paths

A ladder uses two rim segments A and B. Its left ends are encountered
in increasing order in A, and the right ends in decreasing order in B.
The ambient rim is retained separately as a set, since every path is
required to avoid all unassigned rim points, also after taking a
subladder.
-/

noncomputable section
namespace GNRS.Ear
open SimpleGraph Disc Set List

variable {V : Type*} {G : SimpleGraph V} {S R : Set V} {A B L : List V}
    {n m k d t : ℕ}

/-- Ordered endpoints and their mutually disjoint connecting sets. -/
structure Ladder (G : SimpleGraph V) (S R : Set V) (A B : List V) (n : ℕ) where
  x : Fin n → V
  y : Fin n → V
  bar : Fin n → Set V
  path : ∀ i, Thread G S R (x i) (y i) (bar i)
  apart : ∀ i j, i ≠ j → Disjoint (bar i) (bar j)
  left : ∀ i, x i ∈ A
  right : ∀ i, y i ∈ B
  asc : ∀ i j, i < j → [x i,x j] <+ A
  desc : ∀ i j, i < j → [y j,y i] <+ B

lemma on_take (i : Fin L.length) (h : i.val < t) :
    ∃ j : Fin (L.take t).length, j.val = i.val ∧ (L.take t).get j = L.get i := by
  exact ⟨⟨i.val,by simp; omega⟩,rfl,by simp⟩

lemma on_drop (i : Fin L.length) (h : t ≤ i.val) :
    ∃ j : Fin (L.drop t).length, j.val + t = i.val ∧ (L.drop t).get j = L.get i := by
  refine ⟨⟨i.val - t,by simp; omega⟩,by dsimp; omega,?_⟩
  simp [Nat.add_sub_of_le h]

theorem ladder (nd : L.Nodup) (inside : nodes L ⊆ S)
    (hk : 4 ≤ k) (hm : 1 ≤ m) (size : m + k - 2 ≤ d)
    (absent : ¬ Crooked G S L.get k)
    (bad : ¬ Depth.Bounded (Steiner.internal G S) L.get d) :
    ∃ A B, L = A ++ B ∧ Nonempty (Ladder G S (nodes L) A B m) := by
  obtain ⟨t,a,b,U,h,left,right,inc,dec⟩ := ordered nd.injective_get
    (by rw [← nodes_range]; exact inside) hk hm size absent bad
  choose i hi ei using fun j => on_take (a j) (left j)
  choose l hl el using fun j => on_drop (b j) (right j)
  refine ⟨L.take t,L.drop t,(List.take_append_drop t L).symm,
    ⟨fun j => L.get (a j),fun j => L.get (b j),U,?_,h.apart,?_,?_,?_,?_⟩⟩
  · intro j
    rw [nodes_range]
    exact (h.path j).thread nd.injective_get (h.ne j)
  · intro j
    exact ei j ▸ List.get_mem _ (i j)
  · intro j
    exact el j ▸ List.get_mem _ (l j)
  · intro j u ju
    rw [← ei j,← ei u,pair_indices (nd.sublist (List.take_sublist _ _))]
    have inc' := inc ju
    have q := hi j
    have r := hi u
    omega
  intro j u ju
  rw [← el j,← el u,pair_indices (nd.sublist (List.drop_sublist _ _))]
  have dec' := dec ju
  have q := hl j
  have r := hl u
  omega

namespace Ladder

variable (s : Ladder G S R A B n)

/-- Read the ladder from its opposite end. -/
def mirror : Ladder G S R B A n where
  x i := s.y i.rev
  y i := s.x i.rev
  bar i := s.bar i.rev
  path _ := (s.path _).symm
  apart _ _ ne := s.apart _ _ (fun h => ne (Fin.rev_injective h))
  left _ := s.right _
  right _ := s.left _
  asc i j h := s.desc j.rev i.rev (Fin.rev_lt_rev.mpr h)
  desc i j h := s.asc j.rev i.rev (Fin.rev_lt_rev.mpr h)

/-- The union of all path reserves in a ladder. -/
def tracks : Set V := ⋃ i, s.bar i

lemma support (i) : s.bar i ⊆ s.tracks := Set.subset_iUnion _ i

lemma tracks_sub : s.tracks ⊆ S := Set.iUnion_subset fun i => (s.path i).sub

lemma tracks_rim : s.tracks ∩ R ⊆ nodes A ∪ nodes B := by
  rintro x ⟨hx,rx⟩
  obtain ⟨i,m⟩ := Set.mem_iUnion.mp hx
  rcases (s.path i).ends x m rx with rfl|rfl
  · exact .inl (s.left i)
  exact .inr (s.right i)

lemma mirror_tracks : s.mirror.tracks = s.tracks := by
  ext v
  constructor
  · rintro m
    obtain ⟨i,u⟩ := Set.mem_iUnion.mp m
    exact s.support i.rev u
  intro m
  obtain ⟨i,u⟩ := Set.mem_iUnion.mp m
  exact s.mirror.support i.rev (by simpa [mirror] using u)

end Ladder

#print axioms Ladder
#print axioms on_take
#print axioms on_drop
#print axioms ladder
#print axioms Ladder.mirror
#print axioms Ladder.tracks
#print axioms Ladder.support
#print axioms Ladder.tracks_sub
#print axioms Ladder.tracks_rim
#print axioms Ladder.mirror_tracks
end GNRS.Ear
