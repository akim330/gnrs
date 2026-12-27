import Proofs.Combinatorics.GNRSDepthFanLinks

/-!
# Counting the new faces and darts

A fan adds one triangle per perimeter step. Its directed sides
consist of the reverse perimeter together with the two directions
of the spokes. These three sets are disjoint for a fresh pole.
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

namespace Fan
variable {p u v : A} (nd : L.Nodup) (long : 3 ≤ L.length) (off : p ∉ L)


include nd long in
theorem count (p : A) : (fan p L).ncard = L.length := by
  have inj : Function.Injective (fun t : A × A => [p,t.2,t.1]) := by
    rintro ⟨x,y⟩ ⟨u,v⟩ h
    simp only [List.cons.injEq] at h
    exact Prod.ext h.2.2.1 h.2.1
  rw [fan,Set.ncard_image_of_injective _ inj,Next.card nd (by omega)]

include nd long in
theorem backwards : {e : A × A | Next L e.2 e.1}.ncard = L.length := by
  have eq : {e : A × A | Next L e.2 e.1} = {e : A × A | Next L.reverse e.1 e.2} := by
    ext ⟨x,y⟩
    exact ⟨Next.reverse,fun h => by simpa using Next.reverse h⟩
  rw [eq,Next.card (List.nodup_reverse.mpr nd) (by simp; omega),List.length_reverse]

include nd long off in
theorem dart_count [Finite A] : (darts (fan p L)).ncard = 3 * L.length := by
  let R := {e : A × A | Next L e.2 e.1}
  let P := (fun x => (p,x)) '' nodes L
  let Q := (fun x => (x,p)) '' nodes L
  have eq : darts (fan p L) = R ∪ (P ∪ Q) := by
    ext ⟨x,y⟩
    rw [darts,Set.mem_ofPred_eq,uses long]
    simp [R,P,Q,eq_comm,and_comm]
  have one : Disjoint R (P ∪ Q) := by
    rw [Set.disjoint_left]
    rintro _ h (⟨x,_,rfl⟩ | ⟨x,_,rfl⟩)
    · exact off (Next.right h)
    · exact off (Next.left h)
  have two : Disjoint P Q := by
    rw [Set.disjoint_left]
    rintro _ ⟨x,h,rfl⟩ ⟨y,_,e⟩
    exact off ((Prod.mk.inj e).2 ▸ h)
  have pc : P.ncard = L.length :=
    (Set.ncard_image_of_injective _ (fun _ _ e => (Prod.mk.inj e).2)).trans (nodes_ncard nd)
  have qc : Q.ncard = L.length :=
    (Set.ncard_image_of_injective _ (fun _ _ e => (Prod.mk.inj e).1)).trans (nodes_ncard nd)
  have rc : R.ncard = L.length := backwards nd long
  rw [eq,Set.ncard_union_eq one,Set.ncard_union_eq two,pc,qc,rc]
  omega

#print axioms count
#print axioms backwards
#print axioms dart_count

end Fan
end GNRS.Depth
