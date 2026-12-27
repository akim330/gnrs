import Proofs.Combinatorics.GNRSStripPreserve

/-!
# Tracking the projected reserves inside the strip disk

A protected bar keeps exactly its trace on the final disk. This
trace is connected in the ambient torso, reaches both original pins,
meets no other rim vertex and avoids both new side paths.
-/

noncomputable section
namespace GNRS.Strip
open SimpleGraph Disc Ear Set List

variable {V J : Type*} {G : SimpleGraph V} {S D K A T X Y : Set V}
    {d : Corners V} {P Q : List V} {F : Set (List V)} {x y : V}

/-- The surviving trace of a bar on the local disk is its
surviving trace on the local torso, hence remains connected. -/
lemma Transfer.thread (t : Transfer G S D K T A)
    (c : Carve (torso G (D \ K)) K d T P Q F)
    (p : Thread G D (nodes d.rim) x y X) (rim : nodes d.rim ⊆ K)
    (kept : X ∩ K ⊆ T) (off : Disjoint (d.fronts P Q) (X ∩ K)) :
    Thread (torso G (S \ A)) T (nodes (d.patch P Q)) x y (X ∩ T) ∧
      Disjoint (d.fronts P Q) (X ∩ T) := by
  have r := thread_proj p rim
  have eq : X ∩ T = X ∩ K := Set.Subset.antisymm (fun _ m => ⟨m.1,c.sub m.2⟩)
    (subset_inter inter_subset_left kept)
  rw [eq]
  have old (z) (h : z ∈ X ∩ K) (m : z ∈ nodes d.rim) : z ∈ nodes (d.patch P Q) := by
    rw [d.patch_nodes]
    exact .inl (c.meet.subset ⟨kept h,m⟩)
  refine ⟨⟨kept,r.conn.mono ?_,r.left,r.right,old x r.left r.first,
      old y r.right r.last,r.ne,?_⟩,off⟩
  · intro a b e
    exact (t.same _ (kept a.2) _ (t.keeps b.2.2)).mpr ⟨b.2.2,e⟩
  intro z h m
  rw [d.patch_nodes] at m
  exact r.ends _ h (c.meet.superset (m.resolve_right (Set.disjoint_right.mp off h))).2

/-- Reserve E consists of all the projected internal bars. -/
def reserve (K : Set V) (E : J → Set V) := ⋃ j, E j ∩ K

variable {E : J → Set V}

lemma reserve_le (K : Set V) (E : J → Set V) : reserve K E ⊆ K :=
  Set.iUnion_subset fun _ => inter_subset_right

lemma reserve_dis (K : Set V) (off : ∀ j, Disjoint X (E j)) :
    Disjoint (X ∩ K) (reserve K E) :=
  Set.disjoint_iUnion_right.mpr fun j => (off j).mono inter_subset_left inter_subset_left

variable {a b : J → V}

/-- Every point of a projected reserve can reach an upper pin
via that same reserve. -/
lemma reserve_guide (rim : nodes d.rim ⊆ K)
    (bars : ∀ j, Thread G D (nodes d.rim) (a j) (b j) (E j))
    (start : ∀ j, a j ∈ d.U) :
    Disc.Access (torso G (D \ K)) (reserve K E) (nodes d.U) := by
  intro x m
  obtain ⟨j,h⟩ := Set.mem_iUnion.mp m
  have r := thread_proj (bars j) rim
  exact ⟨a j,start j,Via.along r.conn (Set.subset_iUnion (fun i => E i ∩ K) j) h r.left⟩

#print axioms Transfer.thread
#print axioms reserve
#print axioms reserve_le
#print axioms reserve_dis
#print axioms reserve_guide
end GNRS.Strip
