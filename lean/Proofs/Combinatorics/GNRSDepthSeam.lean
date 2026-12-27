import Proofs.Combinatorics.GNRSDepthResolve

/-!
# Gluing without restrictions on repeated chords

The only intersections that count towards the Euler formula are
shared vertices and common open sides. Subdividing one copy of
every other shared edge realizes this gluing in a larger ambient
type, preserves all actual adjacencies on old labels, and gives
an exact description of the remaining boundary.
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


/-- The shared open darts of two pieces. -/
def overlap (P : J → V → V → Prop) (Q : K → V → V → Prop) :=
  {p : V × V | Exposed P p.1 p.2 ∧ Exposed Q p.1 p.2}

/-- Condition for gluing before resolving repeated chords. -/
structure Seam (S T : Set V) (P : J → V → V → Prop) (Q : K → V → V → Prop) : Prop where
  common : (S ∩ T).Nonempty
  meet : ∀ ⦃x⦄, x ∈ S → x ∈ T → ∃ y, Exposed P x y ∧ Exposed Q x y

namespace Resolved
variable {U W₀ : Set (Reserve V)}
  {B : J → Reserve V → Reserve V → Prop} {C : K → Reserve V → Reserve V → Prop}
  (R : Resolved S T P Q d e U W₀ B C)
include R

theorem endpoints {a b : Reserve V} (g : Side B a b) (l : Side C a b) :
    ∃ x y, original x = a ∧ original y = b := by
  obtain ⟨x,_,hx⟩ := R.inter.subset ⟨R.left.mesh.first g,R.right.mesh.first l⟩
  obtain ⟨y,_,hy⟩ := R.inter.subset ⟨R.left.mesh.last g,R.right.mesh.last l⟩
  exact ⟨x,y,hx,hy⟩

theorem joint (h : Seam S T P Q) : Joint U W₀ B C := by
  refine ⟨by rw [R.inter]; exact h.common.image _,?_,?_⟩
  · intro a u v
    obtain ⟨x,⟨m,n⟩,rfl⟩ := R.inter.subset ⟨u,v⟩
    obtain ⟨y,g,l⟩ := h.meet m n
    exact ⟨original y,R.shared.mpr ⟨g,l⟩⟩
  intro a b g l
  obtain ⟨x,y,rfl,rfl⟩ := R.endpoints g l
  obtain ⟨p,q⟩ := R.shared.mp ⟨g,l⟩
  exact ⟨(R.left.original_border _ _).mpr p,(R.right.original_border _ _).mpr q⟩

theorem overlap_eq :
    arrows B ∩ arrows C = Prod.map original original '' overlap P Q := by
  ext ⟨a,b⟩
  constructor
  · rintro ⟨g,l⟩
    obtain ⟨x,y,hx,hy⟩ := R.endpoints g l
    change original x = a at hx
    change original y = b at hy
    subst a b
    exact ⟨(x,y),R.shared.mp ⟨g,l⟩,rfl⟩
  rintro ⟨⟨x,y⟩,m,e⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  exact R.shared.mpr m

theorem difference (h : Seam S T P Q) {a b : Reserve V} :
    Exposed (glue B C) a b ↔ (Exposed B a b ∧ ¬Exposed C a b) ∨
      (Exposed C a b ∧ ¬Exposed B a b) := by
  rw [Joint.border]
  constructor
  · exact fun m => m.imp (fun ⟨e,n⟩ => ⟨e,fun k => n k.side⟩)
      (fun ⟨e,n⟩ => ⟨e,fun k => n k.side⟩)
  exact fun m => m.imp (fun ⟨e,n⟩ => ⟨e,fun k => n ((R.joint h).exposed e.side k).2⟩)
    (fun ⟨e,n⟩ => ⟨e,fun k => n ((R.joint h).exposed k e.side).1⟩)

theorem open_eq (h : Seam S T P Q) {a b : Reserve V} :
    Exposed (glue B C) a b ↔ ∃ x y, original x = a ∧ original y = b ∧
      ((Exposed P x y ∧ ¬Exposed Q x y) ∨ (Exposed Q x y ∧ ¬Exposed P x y)) := by
  rw [R.difference h]
  constructor
  · rintro (⟨p,n⟩ | ⟨q,n⟩)
    · obtain ⟨x,y,e,rfl,rfl⟩ := (R.left.border _ _).mp p
      exact ⟨x,y,rfl,rfl,.inl ⟨e,mt (R.right.original_border _ _).mpr n⟩⟩
    obtain ⟨x,y,e,rfl,rfl⟩ := (R.right.border _ _).mp q
    exact ⟨x,y,rfl,rfl,.inr ⟨e,mt (R.left.original_border _ _).mpr n⟩⟩
  rintro ⟨x,y,rfl,rfl,e⟩
  rwa [R.left.original_border,R.right.original_border]

theorem attach [Finite V] (h : Seam S T P Q)
    (count : 2*n + 4 + (overlap P Q).ncard = 2*d + 2*e + 2*(S ∩ T).ncard) :
    Mesh (U ∪ W₀) (glue B C) n := by
  apply (R.joint h).join R.left.mesh R.right.mesh
  rw [R.overlap_eq,R.inter,Set.ncard_image_of_injective _ (original_inj.prodMap original_inj),
    Set.ncard_image_of_injective _ original_inj]
  exact count

#print axioms overlap
#print axioms Seam
#print axioms endpoints
#print axioms joint
#print axioms overlap_eq
#print axioms difference
#print axioms open_eq
#print axioms attach

end Resolved
end GNRS.Depth
