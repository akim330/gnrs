import Proofs.Combinatorics.GNRSDepthSplitWalk

/-!
# Links and corners after subdividing a side

At an old vertex, the neighbor map is injective. Hence both the
two-neighbor rule for a polygon and connectivity of the vertex
link lift directly. At the fresh vertex each incident polygon
has the same two neighbors, namely the old endpoints.
-/

noncomputable section
open scoped Classical
namespace GNRS.Depth
open SimpleGraph Vortex

universe u
variable {V : Type u}

open Relation Disc
variable {J K W : Type u} {P : J → V → V → Prop} {Q : K → V → V → Prop}
  {S T : Set V} {d e n : ℕ} {x y z t u v : V} {i j k : J}

namespace Mesh
variable (M : Mesh S P d)

variable (edge : Side P x y) (fresh : z ∉ S)
include M fresh


theorem fresh_ne (h : P i u v) : v ≠ z := fun eq => fresh (eq ▸ M.inside (M.symm h))

theorem new_vertex :
    splitEdge P x y z i z v ↔ P i x y ∧ (v = x ∨ v = y) :=
  Split.middle (fun _ h => fresh (M.inside h))

theorem returns (uz : u ≠ z) (h : splitEdge P x y z i u v) :
    ∃ w, Split.redirect x y z u w = v ∧
      ∀ j, splitEdge P x y z j u v ↔ P j u w := by
  obtain ⟨w,g,rfl⟩ := Split.old (fun _ _ => @M.symm i _ _) uz h
  refine ⟨w,rfl,fun j => ⟨?_,Split.step (fun _ _ => @M.symm j _ _)⟩⟩
  intro e
  obtain ⟨t,q,eq⟩ := Split.old (fun _ _ => @M.symm j _ _) uz e
  have same := Split.redirect_inj (M.fresh_ne fresh q) (M.fresh_ne fresh g) eq
  exact same ▸ q

theorem split_turn (h : splitEdge P x y z i u v) :
    ∃! w, splitEdge P x y z i u w ∧ w ≠ v := by
  by_cases eq : u = z
  · subst u
    obtain ⟨g,hv⟩ := (M.new_vertex fresh).mp h
    simp only [M.new_vertex fresh,g,true_and]
    have ne := M.distinct g
    rcases hv with rfl | rfl
    · exact ⟨y,⟨.inr rfl,ne.symm⟩,fun _ k => k.1.resolve_left k.2⟩
    exact ⟨x,⟨.inl rfl,ne⟩,fun _ k => k.1.resolve_right k.2⟩
  obtain ⟨a,ha,eqv⟩ := M.returns fresh eq h
  have g := (eqv i).mp h
  obtain ⟨b,⟨l,ne⟩,one⟩ := M.turn g
  refine ⟨Split.redirect x y z u b,⟨Split.step (fun _ _ => @M.symm i _ _) l,?_⟩,?_⟩
  · exact fun k => ne (Split.redirect_inj (M.fresh_ne fresh l) (M.fresh_ne fresh g) (k.trans ha.symm))
  rintro w ⟨k,off⟩
  obtain ⟨c,hc,eqc⟩ := M.returns fresh eq k
  have bc := one c ⟨(eqc i).mp k,fun e => off (hc.symm.trans ((congrArg _ e).trans ha))⟩
  subst c
  exact hc.symm

theorem split_pair (a : splitEdge P x y z i u v) (b : splitEdge P x y z j u v)
    (c : splitEdge P x y z k u v) (ji : j ≠ i) (ki : k ≠ i) : j = k := by
  by_cases eq : u = z
  · subst u
    simp only [M.new_vertex fresh] at a b c
    exact M.pair a.1 b.1 c.1 ji ki
  obtain ⟨_,_,h⟩ := M.returns fresh eq a
  exact M.pair ((h i).mp a) ((h j).mp b) ((h k).mp c) ji ki

theorem split_link (a : Side (splitEdge P x y z) u v) (b : Side (splitEdge P x y z) u t) :
    EqvGen (Angle (splitEdge P x y z) u) v t := by
  obtain ⟨i,hi⟩ := a
  obtain ⟨j,hj⟩ := b
  by_cases eq : u = z
  · subst u
    exact .rel _ _ ⟨i,hi,(M.new_vertex fresh).mpr
      ⟨((M.new_vertex fresh).mp hi).1,((M.new_vertex fresh).mp hj).2⟩⟩
  obtain ⟨a,rfl,ra⟩ := M.returns fresh eq hi
  obtain ⟨b,rfl,rb⟩ := M.returns fresh eq hj
  refine map_chain (Split.redirect x y z u) ?_
    (M.link ⟨i,(ra i).mp hi⟩ ⟨j,(rb j).mp hj⟩)
  rintro _ _ ⟨k,g,l⟩
  exact ⟨k,Split.step (fun _ _ => @M.symm k _ _) g,Split.step (fun _ _ => @M.symm k _ _) l⟩

#print axioms fresh_ne
#print axioms new_vertex
#print axioms returns
#print axioms split_turn
#print axioms split_pair
#print axioms split_link

end Mesh
end GNRS.Depth
