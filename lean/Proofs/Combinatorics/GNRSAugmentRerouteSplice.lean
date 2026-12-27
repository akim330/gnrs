import Proofs.Combinatorics.GNRSAugmentRerouteCost
import Proofs.Combinatorics.GNRSDiscLine

/-!
# Splicing at the first visit to a linkage

Orient the fresh segment from the contact back to the unused terminal.
If the endpoint being replaced belongs to another arm or to no arm,
the replacement strictly decreases the linkage cost. The hypotheses
also ensure the replacement has no repeated vertices.
-/

noncomputable section
namespace GNRS.Augment.Reroute
open SimpleGraph Disc

variable {V J : Type*} {G : SimpleGraph V} {A : J → Set V} {j : J}
  {u z a b : V} {P L R C : List V}

/-- A suffix retains the same final vertex, including a singleton suffix. -/
lemma suffix (p : Line G a b (L ++ z :: R)) : Line G z b (z :: R) := by
  refine ⟨⟨R,rfl⟩,?_,p.chain.right_of_append,p.nd.sublist (List.sublist_append_right ..)⟩
  obtain ⟨T,e⟩ := p.last
  have h : z :: R ≠ [] := by simp
  have last : (z :: R).getLast h = b :=
    (List.getLast_append_of_right_ne_nil L _ h).symm.trans
      ((List.getLast_congr _ _ e).trans (List.getLast_append_singleton T))
  exact ⟨_,by rw [← last]; exact (List.dropLast_append_getLast h).symm⟩

/-- A first visit to an occupied set, in a connected reserve.
All vertices after it in the reversed orientation are free. -/
lemma contact {U S : Set V} (conn : (G.induce S).Connected)
    (hu : u ∈ S) (hit : (S ∩ U).Nonempty) :
    ∃ z C, z ∈ U ∧ Line G z u (z :: C) ∧ nodes (z :: C) ⊆ S ∧ Disjoint U (nodes C) := by
  obtain ⟨v,hv,inU⟩ := hit
  obtain ⟨P,p,sub⟩ := (Via.along conn Set.Subset.rfl hv hu).line
  obtain ⟨L,z,C,rfl,hz,away⟩ := last_contact U ⟨v,p.start,inU⟩
  exact ⟨z,C,hz,suffix p,fun _ h => sub (List.mem_append.mpr (.inr h)),
    Set.disjoint_left.mpr fun i hi t => away i t hi⟩


/-- Keep a and the old path up through z. Replace the remainder
by the new segment, losing b and saving at least one unit of cost. -/
theorem splice (line : Line G a b P) (contact : z ∈ P)
    (tail : Line G z u (z :: C)) (apart : Pairwise fun i j => Disjoint (A i) (A j))
    (avoid : Disjoint (nodes P) (nodes C)) (inside : nodes (z :: C) ⊆ A j)
    (outside : b ∉ A j) :
    ∃ T, Line G a u T ∧ nodes T ⊆ nodes P ∪ nodes C ∧ b ∉ T ∧ cost A T < cost A P := by
  obtain ⟨L,R,rfl⟩ := List.append_of_mem contact
  have old : nodes (L ++ [z]) ⊆ nodes (L ++ z :: R) := by
    intro x hx
    have h : x ∈ (L ++ [z]) ++ R := List.mem_append.mpr (.inl hx)
    simpa only [List.append_assoc,List.singleton_append,mem_nodes] using h
  have clean : (L ++ z :: C).Nodup := by
    have p : ((L ++ [z]) ++ R).Nodup := by simpa using line.nd
    rw [show L ++ z :: C = (L ++ [z]) ++ C by simp]
    exact List.nodup_append'.mpr ⟨p.sublist (List.sublist_append_left ..),tail.nd.of_cons,
      fun _ h k => Set.disjoint_left.mp avoid (old h) k⟩
  have hb := line.finish_right (L := L) (M := z :: R) (by simp)
  refine ⟨L ++ z :: C, ⟨?_,?_,List.isChain_split.mpr
    ⟨(List.isChain_split.mp line.chain).1,tail.chain⟩,clean⟩,?_,?_,
      cheaper apart L R C hb outside (fun _ h => inside h)⟩
  · obtain ⟨T,e⟩ := line.first
    cases L with
    | nil => exact ⟨C,congrArg (· :: C) (List.cons.inj e).1⟩
    | cons x L => exact ⟨L ++ z :: C,congrArg (· :: (L ++ z :: C)) (List.cons.inj e).1⟩
  · obtain ⟨T,e⟩ := tail.last
    exact ⟨L ++ T,by rw [e,List.append_assoc]⟩
  · intro x hx
    have h : x ∈ (L ++ [z]) ++ C := by simpa only [List.append_assoc,List.singleton_append,mem_nodes] using hx
    exact (List.mem_append.mp h).imp_left (fun t => old t)
  · intro h
    exact (List.mem_append.mp h).elim (fun h => line.nd.disjoint h hb)
      (fun h => outside (inside h))

#print axioms suffix
#print axioms contact
#print axioms splice

end GNRS.Augment.Reroute
