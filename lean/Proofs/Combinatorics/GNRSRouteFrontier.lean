import Proofs.Combinatorics.GNRSRouteSplice

/-!
# The frontier of the attainable free region

Include every source outside the region and every outside vertex
with a neighbor in it. At a frontier vertex there is a move making
that vertex the last permanent vertex of its arm. This charges the
entire frontier to a single fixed list of arm labels, even though
different witnesses may require different configurations.
-/

noncomputable section
open scoped Classical
namespace GNRS.Route.Rack
open SimpleGraph Set Disc List

variable {V ι : Type*} {G : SimpleGraph V} {S Y : Set V} {r : ι → V}
  {P Q : Rack G S Y r} {x z : V}

def frontier (P : Rack G S Y r) : Set V :=
  {z | z ∉ P.zone ∧ (z ∈ S ∨ ∃ x ∈ P.zone, G.Adj z x)}

/-- Choose a configuration and a path back to a source, with only
its first point occupied. -/
lemma approach (h : z ∈ P.frontier) :
    ∃ Q, Moves P Q ∧ z ∉ Q.free ∧ ∃ s ∈ S, ∃ C,
      Line G z s (z :: C) ∧ nodes C ⊆ Q.free ∧ nodes C ⊆ P.zone := by
  rcases h with ⟨out,h|⟨x,⟨Q,m,s,src,p⟩,e⟩⟩
  · have h' : z ∉ P.free := fun f => out ⟨P,.refl,z,h,Via.refl G f⟩
    exact ⟨P,.refl,h',z,h,[],⟨⟨[],rfl⟩,⟨[],rfl⟩,.singleton _,by simp⟩,by simp,by simp⟩
  have occ : z ∉ Q.free := fun f => out ⟨Q,m,s,src,p.step f e.symm⟩
  obtain ⟨C,c,free⟩ := p.symm.line
  have zone : nodes C ⊆ P.zone := fun y hy =>
    ⟨Q,m,s,src,Via.along c.conn free c.finish hy⟩
  refine ⟨Q,m,occ,s,src,C,⟨⟨C,rfl⟩,?_,?_,?_⟩,free,zone⟩
  · obtain ⟨T,t⟩ := c.last
    exact ⟨z :: T,by rw [t]; rfl⟩
  · obtain ⟨T,rfl⟩ := c.first
    exact List.isChain_cons_cons.mpr ⟨e,c.chain⟩
  exact List.nodup_cons.mpr ⟨fun hz => occ (free hz),c.nd⟩

/-- One vertex per arm suffices to cover all witnesses. -/
lemma last (fail : Disjoint P.zone Y) (h : z ∈ P.frontier) :
    ∃ i, (P.fixed P i).getLast? = some z := by
  obtain ⟨Q,m,occ,s,src,C,line,fresh,inZ⟩ := approach h
  obtain ⟨i,hi⟩ := not_forall.mp (show ¬∀ i, z ∉ (Q.arm i).path from occ)
  obtain ⟨A,B,cut⟩ := List.append_of_mem (not_not.mp hi)
  obtain ⟨W,slide,new⟩ := splice cut src line fresh (fail.mono_left inZ)
  refine ⟨i,?_⟩
  rw [← invariant (m.tail slide) i]
  unfold fixed
  rw [new,List.filter_append,List.filter_cons_of_pos (by simpa using h.1),
    erase_zone inZ]
  simp

/-- Cardinality version, using the range of the partial operation
taking an arm to the last element of its permanent sublist. -/
lemma order [Finite ι] (fail : Disjoint P.zone Y) :
    P.frontier.ncard ≤ Nat.card ι := by
  let f (i : ι) := (P.fixed P i).getLast?
  have s : some '' P.frontier ⊆ Set.range f := by
    rintro _ ⟨z,h,rfl⟩
    exact last fail h
  rw [← Set.ncard_image_of_injective _ (show Function.Injective (@some V) from
    fun _ _ h => Option.some.inj h)]
  apply (Set.ncard_le_ncard s).trans
  rw [← Set.image_univ, ← Set.ncard_univ]
  exact Set.ncard_image_le

/-- A blocked attempt gives an actual separation of the same graph
with S on the first side and Y on the second. -/
theorem blocked [Finite ι] (fail : Disjoint P.zone Y) :
    ∃ A B, Grid.Separation G A B ∧ S ⊆ A ∧ Y ⊆ B ∧ (A ∩ B).ncard ≤ Nat.card ι := by
  refine ⟨P.zone ∪ P.frontier,P.zoneᶜ,⟨?_,?_⟩,?_,?_,?_⟩
  · ext x
    simp only [mem_union,mem_compl_iff,mem_univ,iff_true]
    exact or_iff_not_imp_right.mpr (fun h => .inl (not_not.mp h))
  · intro x a y b e
    have hx : x ∈ P.zone := not_not.mp a.2
    exact b.2 (.inr ⟨b.1,.inr ⟨x,hx,e.symm⟩⟩)
  · intro x h
    exact or_iff_not_imp_left.mpr fun no => ⟨no,.inl h⟩
  · exact fun _ hy hx => Set.disjoint_left.mp fail hx hy
  · have eq : (P.zone ∪ P.frontier) ∩ P.zoneᶜ = P.frontier := by
      ext x
      exact ⟨fun h => h.1.resolve_left h.2,fun h => ⟨.inr h,h.1⟩⟩
    rw [eq]
    exact order fail


#print axioms frontier
#print axioms approach
#print axioms last
#print axioms order
#print axioms blocked

end GNRS.Route.Rack
