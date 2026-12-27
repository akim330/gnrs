import Proofs.Combinatorics.GNRSDepthSubdivide

/-!
# Extending the ambient vertex set of a polygonal mesh

An injection changes only the vertex labels. In particular, later
subdivisions may use vertices outside its range without changing
the labels of the original graph or any of its existing holes.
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


/-- Relabel the endpoints of every polygon. -/
def Promote (η : V → W) (P : J → V → V → Prop) (i : J) (a b : W) :=
  ∃ x y, P i x y ∧ η x = a ∧ η y = b

namespace Promote
variable {η : V → W} (inj : Function.Injective η) {a b : W}

theorem sides : Side (Promote η P) a b ↔ ∃ x y, Side P x y ∧ η x = a ∧ η y = b := by
  constructor
  · rintro ⟨i,x,y,h,rfl,rfl⟩
    exact ⟨x,y,⟨i,h⟩,rfl,rfl⟩
  rintro ⟨x,y,⟨i,h⟩,rfl,rfl⟩
  exact ⟨i,x,y,h,rfl,rfl⟩

theorem darts : arrows (Promote η P) = Prod.map η η '' arrows P := by
  ext ⟨a,b⟩
  rw [arrows,Set.mem_ofPred_eq,sides]
  constructor
  · rintro ⟨x,y,h,rfl,rfl⟩
    exact ⟨(x,y),h,rfl⟩
  rintro ⟨⟨x,y⟩,h,e⟩
  exact ⟨x,y,h,(Prod.mk.inj e).1,(Prod.mk.inj e).2⟩

include inj

theorem at_edge : Promote η P i (η x) (η y) ↔ P i x y := by
  refine ⟨?_,fun h => ⟨x,y,h,rfl,rfl⟩⟩
  rintro ⟨u,v,h,a,b⟩
  exact inj a ▸ inj b ▸ h

theorem at_side : Side (Promote η P) (η x) (η y) ↔ Side P x y :=
  exists_congr fun _ => at_edge inj

theorem at_border : Exposed (Promote η P) (η x) (η y) ↔ Exposed P x y := by
  simp only [Exposed,ExistsUnique,at_edge inj]

theorem border : Exposed (Promote η P) a b ↔ ∃ x y, Exposed P x y ∧ η x = a ∧ η y = b := by
  constructor
  · intro e
    obtain ⟨x,y,_,rfl,rfl⟩ := sides.mp e.side
    exact ⟨x,y,(at_border inj).mp e,rfl,rfl⟩
  rintro ⟨x,y,h,rfl,rfl⟩
  exact (at_border inj).mpr h

variable (M : Mesh S P d)
include M

theorem turn (h : Promote η P i a b) : ∃! c, Promote η P i a c ∧ c ≠ b := by
  obtain ⟨x,y,h,rfl,rfl⟩ := h
  obtain ⟨z,⟨g,ne⟩,one⟩ := M.turn h
  refine ⟨η z,⟨(at_edge inj).mpr g,inj.ne ne⟩,?_⟩
  rintro _ ⟨⟨u,v,h,eq,rfl⟩,off⟩
  have same := inj eq
  subst u
  exact congrArg η (one v ⟨h,fun e => off (congrArg η e)⟩)

theorem link {c : W} (h : Side (Promote η P) a b) (g : Side (Promote η P) a c) :
    EqvGen (Angle (Promote η P) a) b c := by
  obtain ⟨x,y,hxy,rfl,rfl⟩ := sides.mp h
  obtain ⟨u,z,huz,e,rfl⟩ := sides.mp g
  have same := inj e
  subst u
  exact map_chain η (fun _ _ ⟨i,f,l⟩ => ⟨i,(at_edge inj).mpr f,(at_edge inj).mpr l⟩)
    (M.link hxy huz)

theorem mesh : Mesh (η '' S) (Promote η P) d := by
  refine ⟨M.finite,?_,?_,?_,?_,fun _ _ _ => turn inj M,?_,?_,fun _ _ _ => link inj M,
    M.inhabited.image _,?_,?_⟩
  · rintro i _ _ ⟨x,y,h,rfl,rfl⟩
    exact ⟨y,x,M.symm h,rfl,rfl⟩
  · rintro i _ _ ⟨x,y,h,rfl,rfl⟩
    exact ⟨x,M.inside h,rfl⟩
  · rintro i _ _ ⟨x,y,h,rfl,rfl⟩
    exact inj.ne (M.distinct h)
  · intro i
    obtain ⟨x,y,h⟩ := M.used i
    exact ⟨η x,η y,(at_edge inj).mpr h⟩
  · rintro i _ _ _ _ ⟨x,y,h,rfl,rfl⟩ ⟨z,t,k,rfl,rfl⟩
    exact map_chain η (fun _ _ => (at_edge inj).mpr) (M.polygon h k)
  · rintro _ _ i j k ⟨x,y,h,rfl,rfl⟩ g l
    exact M.pair h ((at_edge inj).mp g) ((at_edge inj).mp l)
  · rintro _ _ ⟨x,h,rfl⟩ ⟨y,g,rfl⟩
    exact map_chain η (fun _ _ => (at_side inj).mpr) (M.connected h g)
  rw [darts,Set.ncard_image_of_injective _ (inj.prodMap inj),Set.ncard_image_of_injective _ inj]
  exact M.euler

#print axioms Promote
#print axioms sides
#print axioms darts
#print axioms at_edge
#print axioms at_side
#print axioms at_border
#print axioms border
#print axioms turn
#print axioms link
#print axioms mesh

end Promote
end GNRS.Depth
