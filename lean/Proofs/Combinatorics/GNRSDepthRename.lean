import Proofs.Combinatorics.GNRSDepthClosed

/-!
# Label changes for families of faces

Map polygon labels by an injection, for example to introduce a
new vertex for a fan. Incidences, corner connectivity and both
cardinality terms in the disk identity are preserved.
-/

noncomputable section
open scoped Classical
namespace GNRS.Depth
open SimpleGraph Vortex

universe u
variable {V : Type u}

variable {J A B : Type*} {G : SimpleGraph V}
open Relation

open Disc
variable {L : List A} {x y z : A}

variable {F K : Set (List A)} {η : A → B} {u v : B}


theorem map_chain {R : A → A → Prop} {S : B → B → Prop} (f : A → B)
    (step : ∀ x y, R x y → S (f x) (f y)) (h : EqvGen R x y) : EqvGen S (f x) (f y) := by
  induction h with
  | rel a b e => exact .rel _ _ (step a b e)
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih jh => exact .trans _ _ _ ih jh

theorem map_uses : Uses (List.map η '' F) u v ↔
    ∃ x y, Uses F x y ∧ η x = u ∧ η y = v := by
  constructor
  · rintro ⟨_,⟨f,hf,rfl⟩,e⟩
    obtain ⟨x,y,h,hx,hy⟩ := e.of_map
    exact ⟨x,y,⟨f,hf,h⟩,hx,hy⟩
  rintro ⟨x,y,⟨f,hf,h⟩,rfl,rfl⟩
  exact ⟨_,⟨f,hf,rfl⟩,h.map _⟩

theorem map_inc : Inc (List.map η '' F) u v ↔
    ∃ x y, Inc F x y ∧ η x = u ∧ η y = v := by
  simp only [Inc,map_uses]
  constructor
  · rintro (⟨x,y,h,hx,hy⟩ | ⟨y,x,h,hy,hx⟩)
    · exact ⟨x,y,.inl h,hx,hy⟩
    · exact ⟨x,y,.inr h,hx,hy⟩
  rintro ⟨x,y,h|h,hx,hy⟩
  · exact .inl ⟨x,y,h,hx,hy⟩
  exact .inr ⟨y,x,h,hy,hx⟩

theorem rename_faces (D : Faces F) (inj : Function.Injective η) :
    Faces (List.map η '' F) := by
  refine ⟨D.finite.image _,?_,?_,?_,?_⟩
  · rintro _ ⟨f,hf,rfl⟩
    exact (D.simple _ hf).map inj
  · rintro _ ⟨f,hf,rfl⟩
    rw [List.length_map]
    exact D.size _ hf
  · rintro a b _ _ ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩ e l
    obtain ⟨x,y,h,rfl,rfl⟩ := e.of_map
    obtain ⟨z,t,k,hx,hy⟩ := l.of_map
    have eq := inj hx
    have er := inj hy
    subst z t
    exact congrArg _ (D.unique hf hg h k)
  intro a b c ab ac
  obtain ⟨x,y,h,rfl,rfl⟩ := map_inc.mp ab
  obtain ⟨w,z,k,eq,rfl⟩ := map_inc.mp ac
  have same := inj eq
  subst w
  refine map_chain η ?_ (D.vertex h k)
  rintro _ _ ⟨f,hf,g,l⟩
  exact ⟨_,⟨f,hf,rfl⟩,g.map _,l.map _⟩

theorem rename_count (F : Set (List A)) (inj : Function.Injective η) :
    (List.map η '' F).ncard = F.ncard :=
  Set.ncard_image_of_injective _ (List.map_injective_iff.mpr inj)

theorem rename_darts (F : Set (List A)) (inj : Function.Injective η) :
    (darts (List.map η '' F)).ncard = (darts F).ncard := by
  have eq : darts (List.map η '' F) = Prod.map η η '' darts F := by
    ext ⟨u,v⟩
    rw [darts,Set.mem_ofPred_eq,map_uses]
    constructor
    · rintro ⟨x,y,h,rfl,rfl⟩
      exact ⟨(x,y),h,rfl⟩
    rintro ⟨⟨x,y⟩,h,e⟩
    exact ⟨x,y,h,(Prod.mk.inj e).1,(Prod.mk.inj e).2⟩
  rw [eq,Set.ncard_image_of_injective _ (inj.prodMap inj)]

#print axioms map_chain
#print axioms map_uses
#print axioms map_inc
#print axioms rename_faces
#print axioms rename_count
#print axioms rename_darts

end GNRS.Depth
