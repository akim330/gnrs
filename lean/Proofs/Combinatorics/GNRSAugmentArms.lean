import Proofs.Combinatorics.GNRSAugmentArmsLine
import Proofs.Combinatorics.GNRSAugmentRerouteSplice

/-!
# The first rerouting in leap augmentation

This is the first step of Kawarabayashi, Thomas and Wollan,
arXiv:2010.12397, `lem:augmentleap` in `secSpaths.tex`. We keep the
chord reserves fixed. If one meets the linkage but contains none of
the arm starts, walk from one of its terminals to the first arm contact,
then read this fresh segment backwards up to its first terminal. Splice
there, preserving the arm's target. The removed segment left this
reserve and therefore had positive cost. The new segment is free.
-/

namespace GNRS.Augment
open SimpleGraph Set Disc

variable {V I J : Type*} {G : SimpleGraph V} {S X Y U D : Set V} {Q : I → Set V}
  {a b : I → V} {A : J → Set V} {s y : J → V}

namespace ArmLine

/-- A segment from the occupied set to a terminal in the same
connected reserve. The second cut is important when a path to the
chosen terminal could pass through another terminal first. -/
lemma segment (conn : (G.induce D).Connected) (term : (D ∩ X).Nonempty)
    (hit : (D ∩ U).Nonempty) :
    ∃ z u C, z ∈ U ∧ u ∈ X ∧ Line G z u (z :: C) ∧ nodes (z :: C) ⊆ D ∧
      Disjoint U (nodes C) ∧ ∀ v ∈ C, v ∈ X → v = u := by
  obtain ⟨t,ht,tx⟩ := term
  obtain ⟨z,P,hz,p,sub,away⟩ := Reroute.contact conn ht hit
  obtain ⟨u,L,hu,l,inside,clear⟩ := Reroute.contact (U := X) p.conn
    (show z ∈ nodes (z :: P) from p.start) ⟨t,p.finish,tx⟩
  have r := l.reverse
  obtain ⟨C,eq⟩ := r.first
  rw [eq] at r
  have back : nodes (z :: C) = nodes (u :: L) := by rw [← eq,nodes_reverse]
  refine ⟨z,u,C,hz,hu,r,back.symm ▸ inside.trans sub,?_,?_⟩
  · -- Reversing a simple path puts its contact at the head only.
    apply away.mono_right
    intro v hv
    have ne : v ≠ z := fun e => (List.nodup_cons.mp r.nd).1 (e ▸ hv)
    have h : v ∈ nodes (z :: C) := List.mem_cons_of_mem _ hv
    rw [back] at h
    exact (List.mem_cons.mp (inside h)).resolve_left ne
  · intro v hv hx
    have h : v ∈ nodes (z :: C) := List.mem_cons_of_mem _ hv
    rw [back] at h
    exact (List.mem_cons.mp h).resolve_right (fun t => Set.disjoint_left.mp clear hx t)

/-- A hit on a reserve with unused terminals permits a strict local
improvement. The arm to change is the first one reached from the
reserve terminal, which need not be the arm witnessing the hit. -/
lemma improve (P : Pairs G X Q a b) (qS : ∀ i, Q i ⊆ S)
    (f : ∀ j, ArmLine G S X (y j))
    (apart : Pairwise fun i j => Disjoint (nodes (f i).path) (nodes (f j).path))
    {i : I} {j : J} (hit : (Q i ∩ nodes (f j).path).Nonempty)
    (unused : ∀ k, (f k).start ∉ Q i) :
    ∃ k, ∃ w : ArmLine G S X (y k),
      (∀ m, k ≠ m → Disjoint (nodes w.path) (nodes (f m).path)) ∧
      Reroute.cost Q w.path < Reroute.cost Q (f k).path := by
  let U := {v | ∃ k, v ∈ nodes (f k).path}
  have occupied (k : J) : nodes (f k).path ⊆ U := fun _ h => ⟨k,h⟩
  obtain ⟨v,hv,hj⟩ := hit
  obtain ⟨z,u,C,⟨k,hk⟩,hu,line,sub,fresh,clean⟩ :=
    segment (P.conn i) ⟨a i,P.major_mem i,P.major_in i⟩
      (show (Q i ∩ U).Nonempty from ⟨v,hv,occupied j hj⟩)
  obtain ⟨T,p,inside,drop,lower⟩ := Reroute.splice (f k).line hk line P.disjoint
    (fresh.mono_left (occupied k)) sub (unused k)
  have safe : nodes T ⊆ S :=
    inside.trans (union_subset (f k).sub (fun _ h => qS i (sub (List.mem_cons_of_mem _ h))))
  have only : ∀ x ∈ T, x ∈ X → x = u := by
    intro x hx hX
    rcases inside hx with old | new
    · exact (drop ((f k).only _ old hX ▸ hx)).elim
    · exact clean x new hX
  refine ⟨k,⟨u,T,p,safe,hu,only⟩,?_,lower⟩
  intro m ne
  apply Set.disjoint_left.mpr
  intro x hx hm
  rcases inside hx with old | new
  · exact Set.disjoint_left.mp (apart ne) old hm
  · exact Set.disjoint_left.mp fresh (occupied m hm) new

#print axioms segment
#print axioms improve
end ArmLine

namespace Arms

/-- Choose a rerouting preserving a specified target in each original
arm. Every fixed reserve touched by a resulting arm contains the start
of some arm. By `Pairs.terminal` this start is a reserve endpoint. -/
theorem reroute_to [Fintype J] (R : Arms G X Y A s) (P : Pairs G X Q a b)
    (qS : ∀ i, Q i ⊆ S) (aS : ∀ j, A j ⊆ S) (hy : ∀ j, y j ∈ A j ∩ Y) :
    ∃ B : J → Set V, ∃ t, Arms G X Y B t ∧ (∀ j, B j ⊆ S) ∧ (∀ j, y j ∈ B j) ∧
      ∀ i j, (Q i ∩ B j).Nonempty → ∃ j', t j' ∈ Q i := by
  obtain ⟨w,apart⟩ := ArmLine.extract R aS (fun j => (hy j).1)
  obtain ⟨f,sep,least⟩ := ArmLine.least Q w apart
  refine ⟨_,_,ArmLine.arms f sep (fun j => (hy j).2),fun j => (f j).sub,
    fun j => (f j).line.start,?_⟩
  intro i j hit
  by_contra! unused
  obtain ⟨k,p,fresh,lower⟩ := ArmLine.improve P qS f sep hit unused
  exact (least k p fresh).not_gt lower

/-- The initial rerouting in KTW's leap augmentation lemma. The arm
indices are unchanged, including when the family is empty. -/
theorem reroute [Fintype J] (R : Arms G X Y A s) (P : Pairs G X Q a b)
    (qS : ∀ i, Q i ⊆ S) (aS : ∀ j, A j ⊆ S) :
    ∃ B : J → Set V, ∃ t, Arms G X Y B t ∧ (∀ j, B j ⊆ S) ∧
      ∀ i j, (Q i ∩ B j).Nonempty → ∃ j', t j' ∈ Q i := by
  choose y hy using R.hit
  obtain ⟨B,t,arms,sub,_,cover⟩ := R.reroute_to P qS aS (y := y) hy
  exact ⟨B,t,arms,sub,cover⟩

#print axioms reroute_to
#print axioms reroute

end Arms
end GNRS.Augment
