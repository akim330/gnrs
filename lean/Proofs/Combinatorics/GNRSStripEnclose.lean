import Proofs.Combinatorics.GNRSStripFrontier

/-!
# A barrier at one bank traps a bracketed terminal

The two ends of a connected set missing the deep region lie on
one bank. Starting between those ends, every avoiding path stays
in the planar region of that bank. Indeed an exit would extend
along the frontier to the unused position z and give a cross.
-/

noncomputable section
namespace GNRS.Strip
open SimpleGraph Disc Set List

variable {V : Type*} {X : SimpleGraph V} {I C : Set V} {A B : List V}
    {a b c d x y : V}

/-- The two alternatives excluded by a barrier in Route.Band. -/
def BlocksPair (X : SimpleGraph V) (I C : Set V) (x y : V) :=
  ¬ Via X Cᶜ x y ∧ ¬ (Route.Access X I C x ∧ Route.Access X I C y)

lemma BlocksPair.symm (h : BlocksPair X I C x y) : BlocksPair X I C y x :=
  ⟨fun p => h.1 p.symm,fun t => h.2 t.symm⟩

namespace Frontier
variable (f : Frontier X I A B)
include f

lemma trapped (conn : (X.induce C).Connected) (off : Disjoint C I)
    (m : x ∈ C) (h : x ∈ A) : C ⊆ f.U := by
  intro y n
  apply propagate conn m (f.start h) _ n
  intro u _ v hv e r
  exact (f.stop r e).2.resolve_right (fun t => Set.disjoint_left.mp off hv t.1)

lemma apart (conn : (X.induce C).Connected) (off : Disjoint C I)
    (m : x ∈ C) (n : y ∈ C) (h : x ∈ A) (k : y ∈ B) : False :=
  Set.disjoint_left.mp f.opposite (f.trapped conn off m h n) k

lemma planar (conn : (X.induce C).Connected) (s : C ⊆ f.U) : (f.P.induce C).Connected :=
  conn.mono (fun u _ e => (f.stop (s u.2) e).1)

lemma pair (conn : (X.induce C).Connected) (sub : C ⊆ f.U)
    (u : a ∈ C) (v : c ∈ C) (p : Via f.P Cᶜ b d) : Pair f.P Set.univ a b c d := by
  obtain ⟨T,t,h,x,y⟩ := p
  exact ⟨C,T,subset_univ _,subset_univ _,f.planar conn sub,h,
    Set.disjoint_left.mpr (fun _ m n => t n m),u,v,x,y⟩

lemma enclose (conn : (X.induce C).Connected) (off : Disjoint C I)
    (u : a ∈ C) (v : c ∈ C) (o : [a,b,c] <+ A) (p : Via X Cᶜ b d) :
    d ∈ f.U ∧ Via f.P Cᶜ b d := by
  have sub := f.trapped conn off u (o.subset (by simp))
  have blocked : ¬ Via f.P Cᶜ b f.z :=
    fun t => f.clear (o.append (List.Sublist.refl [f.z])) (f.pair conn sub u v t)
  obtain ⟨T,s,h,l,r⟩ := p
  apply propagate (P := fun y => y ∈ f.U ∧ Via f.P Cᶜ b y)
    h l ⟨f.start (o.subset (by simp)),Via.refl f.P (s l)⟩ _ r
  intro x _ y hy e k
  obtain ⟨edge,stay⟩ := f.stop k.1 e
  have step := k.2.step (s hy) edge
  refine ⟨stay.resolve_right ?_,step⟩
  rintro ⟨_,back⟩
  exact blocked (step.trans (back.mono (Set.compl_subset_compl.mpr sub)))

theorem bars (conn : (X.induce C).Connected) (off : Disjoint C I)
    (u : a ∈ C) (v : c ∈ C) (o : [a,b,c] <+ A)
    (order : [a,b,c,d] <+ A ∨ [d,a,b,c] <+ A ∨ d ∈ B) : BlocksPair X I C b d := by
  have sub := f.trapped conn off u (o.subset (by simp))
  constructor
  · intro p
    obtain ⟨m,r⟩ := f.enclose conn off u v o p
    have bad := f.pair conn sub u v r
    rcases order with t|t|t
    · exact f.clear (List.sublist_append_of_sublist_left t) bad
    · exact f.clear (List.sublist_append_of_sublist_left t) bad.rotate.rotate.rotate
    exact Set.disjoint_left.mp f.opposite m t
  rintro ⟨⟨z,h,p⟩,_⟩
  exact Set.disjoint_left.mp f.away (f.enclose conn off u v o p).1 h

end Frontier

#print axioms BlocksPair
#print axioms BlocksPair.symm
#print axioms Frontier.trapped
#print axioms Frontier.apart
#print axioms Frontier.planar
#print axioms Frontier.pair
#print axioms Frontier.enclose
#print axioms Frontier.bars
end GNRS.Strip
