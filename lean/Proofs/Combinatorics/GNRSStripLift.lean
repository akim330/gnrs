import Proofs.Combinatorics.GNRSStripFlaps
import Proofs.Combinatorics.GNRSEarCompress

/-!
# Preserving guarded access under local compression

A simple path with retained ends is covered by the expansion of
its projection. A discarded component through an interior point of
the path reaches distinct retained vertices to the left and right.
Consequently expanding a path which avoids the projected guards
cannot meet one of the original guards, by the four-port obstruction.
-/

noncomputable section
namespace GNRS.Strip
open SimpleGraph Disc Ear Set List

variable {V I : Type*} {G : SimpleGraph V} {D C K : Set V}
    {B : I → Set V} {P : List V} {a b : V}

lemma line_expand (p : Line G a b P) (sub : nodes P ⊆ D) (ha : a ∈ K) (hb : b ∈ K) :
    nodes P ⊆ expand G (D \ K) (nodes P ∩ K) := by
  intro z hz
  by_cases zk : z ∈ K
  · exact .inl ⟨hz,zk⟩
  obtain ⟨L,R,rfl⟩ := List.append_of_mem (mem_nodes.mp hz)
  have q : Line G a b ((L ++ [z]) ++ R) := by simpa using p
  have l : nodes (L ++ [z]) ⊆ nodes (L ++ z :: R) := by
    intro v h
    simp only [mem_nodes,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at h ⊢
    exact h.imp_right Or.inl
  have r : nodes (z :: R) ⊆ nodes (L ++ z :: R) :=
    fun _ h => List.mem_append_right _ h
  have left := chain_connected q.chain.left_of_append (by simp)
  have right := chain_connected p.chain.right_of_append (by simp)
  obtain ⟨i,hi,x,⟨hx,kx⟩,ix⟩ := part_exit left
    (show z ∈ nodes (L ++ [z]) \ K from ⟨by simp,zk⟩) ⟨a,q.start_left (by simp),ha⟩
  obtain ⟨j,hj,y,⟨hy,ky⟩,jy⟩ := part_exit right
    (show z ∈ nodes (z :: R) \ K from ⟨by simp,zk⟩) ⟨b,p.finish_right (by simp),hb⟩
  have diff : x ≠ y := by
    rintro rfl
    rcases List.mem_append.mp hx with u | u
    · exact p.nd.disjoint u hy
    exact zk ((List.mem_singleton.mp u) ▸ kx)
  have zd : z ∈ D \ K := ⟨sub hz,zk⟩
  have u : i ∈ part G (D \ K) z := Via.mono hi (sdiff_subset_sdiff_left (l.trans sub))
  have v : j ∈ part G (D \ K) z := Via.mono hj (sdiff_subset_sdiff_left (r.trans sub))
  exact expand_body (A := nodes (L ++ z :: R) ∩ K) G ⟨l hx,kx⟩ ⟨r hy,ky⟩ diff (part_sub G _ _)
    ⟨part_connected _ zd,⟨i,u,ix.symm⟩,⟨j,v,jy.symm⟩⟩ (mem_part G zd)

/-- A projected path avoiding the guards can be expanded while
still avoiding every guard. -/
lemma zone_lift [Finite V] (inside : K ⊆ D) (small : Small G D K)
    (full : ∀ i, B i ⊆ expand G (D \ K) (B i ∩ K)) :
    zone (torso G (D \ K)) K C (fun i => B i ∩ K) ⊆ zone G D C B := by
  rintro x ⟨z,hz,A,s,c,hx,az⟩
  have sub : A ⊆ K := s.trans sdiff_subset
  have d : expand G (D \ K) A ⊆ D := expand_sub (sub.trans inside) sdiff_subset
  refine ⟨z,hz,_,?_,expand_connected c,.inl hx,.inl az⟩
  intro u hu
  refine ⟨d hu,?_⟩
  intro h
  obtain ⟨i,bi⟩ := Set.mem_iUnion.mp h
  have off : Disjoint A (B i ∩ K) :=
    Set.disjoint_left.mpr fun _ m b => (s m).2 (Set.mem_iUnion.mpr ⟨i,b⟩)
  exact Set.disjoint_left.mp (small.separate sub inter_subset_right off) hu (full i bi)

#print axioms line_expand
#print axioms zone_lift
end GNRS.Strip
