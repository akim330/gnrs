import Proofs.Combinatorics.GNRSRouteMoves

/-!
# Splicing arms from an unused corridor

An unused path off the arms can replace the suffix of an arm
starting at a point adjacent to the path. We also allow immediate
termination at a source. These are precisely the two types of
vertices we will have to pay for in the separation.
-/

noncomputable section
open scoped Classical
namespace GNRS.Route.Rack
open SimpleGraph Set Disc List

variable {V ι : Type*} {G : SimpleGraph V} {S Y : Set V} {r : ι → V}
  {P Q W : Rack G S Y r} {A B C : List V} {i : ι} {s z x : V}

/-- Update a single arm and retain pairwise disjointness. -/
lemma exchange (a : Arm G S Y (r i))
    (apart : ∀ j, j ≠ i → Disjoint (nodes a.path) (nodes (P.arm j).path)) :
    ∃ Q : Rack G S Y r, Q.arm i = a ∧ ∀ j, j ≠ i → Q.arm j = P.arm j := by
  let f := Function.update P.arm i a
  have eq : f i = a := Function.update_self ..
  have same : ∀ j, j ≠ i → f j = P.arm j := fun _ h => Function.update_of_ne h ..
  refine ⟨⟨f,?_⟩,eq,same⟩
  intro j k h
  by_cases ji : j = i
  · subst j
    rw [eq,same k h.symm]
    exact apart k h.symm
  by_cases ki : k = i
  · subst k
    rw [eq,same j ji]
    exact (apart j ji).symm
  rw [same j ji,same k ki]
  exact P.apart j k h

/-- A path from z can be used as a replacement when its tail
misses both every arm and Y. -/
lemma splice (cut : (P.arm i).path = A ++ z :: B) (src : s ∈ S)
    (line : Line G z s (z :: C)) (fresh : nodes C ⊆ P.free) (clear : Disjoint (nodes C) Y) :
    ∃ Q, Slide P Q ∧ (Q.arm i).path = A ++ z :: C := by
  have p := (P.arm i).line
  rw [cut] at p
  have old {y : V} (h : y ∈ A ++ [z]) : y ∈ (P.arm i).path := by
    rw [cut]
    simpa using (List.mem_append.mpr (.inl h) : y ∈ (A ++ [z]) ++ B)
  have ne : (A ++ z :: C).Nodup := by
    rw [show A ++ z :: C = (A ++ [z]) ++ C by simp]
    refine List.nodup_append'.mpr ⟨?_,line.nd.of_cons,fun y hy hc => fresh hc i (old hy)⟩
    have q : ((A ++ [z]) ++ B).Nodup := by simpa using p.nd
    exact q.sublist (List.sublist_append_left ..)
  have h : Line G (r i) s (A ++ z :: C) := by
    refine ⟨?_,?_, List.isChain_split.mpr ⟨(List.isChain_split.mp p.chain).1,line.chain⟩,ne⟩
    · obtain ⟨T,e⟩ := p.first
      cases A with
      | nil => exact ⟨C,congrArg (· :: C) (List.cons.inj e).1⟩
      | cons u U => exact ⟨U ++ z :: C,congrArg (· :: (U ++ z :: C)) (List.cons.inj e).1⟩
    obtain ⟨T,e⟩ := line.last
    exact ⟨A ++ T,by rw [e,List.append_assoc]⟩
  have cover {y : V} (h : y ∈ A ++ z :: C) : y ∈ (P.arm i).path ∨ y ∈ C := by
    have hc : y ∈ (A ++ [z]) ++ C := by simpa using h
    exact (List.mem_append.mp hc).imp_left old
  have good : ∀ y ∈ A ++ z :: C, y ∈ Y → y = r i := by
    intro y hy t
    exact (P.arm i).clean y ((cover hy).resolve_right (fun hc =>
      Set.disjoint_left.mp clear hc t)) t
  let a : Arm G S Y (r i) := ⟨s,src,_,h,good⟩
  have apart : ∀ j, j ≠ i → Disjoint (nodes a.path) (nodes (P.arm j).path) := by
    intro j ji
    apply Set.disjoint_left.mpr
    intro y hy hj
    rcases cover hy with u|v
    · exact Set.disjoint_left.mp (P.apart i j ji.symm) u hj
    exact fresh v j hj
  obtain ⟨Q,e,same⟩ := exchange a apart
  have path : (Q.arm i).path = A ++ z :: C := by rw [e]
  refine ⟨Q,⟨i,same,A ++ [z],B,C,by simpa using cut,by simpa using path,?_⟩,path⟩
  exact Set.disjoint_left.mpr fun y hy hc => fresh hc i (by rw [cut]; simp [mem_nodes.mp hy])


#print axioms exchange
#print axioms splice

end GNRS.Route.Rack
