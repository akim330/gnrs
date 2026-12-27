import Proofs.Combinatorics.GNRSDepthJoint

/-!
# Gluing two meshes and counting the change of genus

The new Euler parameter is computed by inclusion-exclusion on
vertices and directed sides. For example, a disk attached along
a union of r disjoint paths adds r minus one. The orientations of
their traversals do not enter this calculation.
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

namespace Joint
variable (h : Joint S T P Q)


variable (M : Mesh S P d) (N : Mesh T Q e)

theorem left (path : EqvGen (Angle P x) y z) : EqvGen (Angle (glue P Q) x) y z :=
  EqvGen.mono (fun _ _ ⟨i,a,b⟩ => ⟨.inl i,a,b⟩) _ _ path

theorem right (path : EqvGen (Angle Q x) y z) : EqvGen (Angle (glue P Q) x) y z :=
  EqvGen.mono (fun _ _ ⟨i,a,b⟩ => ⟨.inr i,a,b⟩) _ _ path

include h M N

theorem cross (a : Side P x y) (b : Side Q x z) : EqvGen (Angle (glue P Q) x) y z := by
  obtain ⟨t,g,l⟩ := h.meet (M.first a) (N.first b)
  exact .trans _ _ _ (left (M.link a g)) (right (N.link l b))

theorem link (a : Side (glue P Q) x y) (b : Side (glue P Q) x z) :
    EqvGen (Angle (glue P Q) x) y z := by
  rcases side.mp a with a|a <;> rcases side.mp b with b|b
  · exact left (M.link a b)
  · exact h.cross M N a b
  · exact .symm _ _ (h.cross M N b a)
  exact right (N.link a b)

theorem connected (hx : x ∈ S ∪ T) (hy : y ∈ S ∪ T) : EqvGen (Side (glue P Q)) x y := by
  obtain ⟨c,cs,ct⟩ := h.common
  have reach (v : V) (hv : v ∈ S ∪ T) : EqvGen (Side (glue P Q)) c v := by
    rcases hv with hs|ht
    · exact EqvGen.mono (fun _ _ e => side.mpr (.inl e)) _ _ (M.connected cs hs)
    exact EqvGen.mono (fun _ _ e => side.mpr (.inr e)) _ _ (N.connected ct ht)
  exact .trans _ _ _ (.symm _ _ (reach x hx)) (reach y hy)

theorem join [Finite V]
    (count : 2*n + 4 + (arrows P ∩ arrows Q).ncard =
      2*d + 2*e + 2*(S ∩ T).ncard) : Mesh (S ∪ T) (glue P Q) n := by
  have _ := M.finite
  have _ := N.finite
  refine ⟨inferInstance,?_,?_,?_,?_,?_,?_,fun _ _ _ _ _ => h.pair M N,
    fun _ _ _ => h.link M N,M.inhabited.mono Set.subset_union_left,fun _ _ => h.connected M N,?_⟩
  · rintro (i|i) _ _ g
    · exact M.symm g
    exact N.symm g
  · rintro (i|i) _ _ g
    · exact .inl (M.inside g)
    exact .inr (N.inside g)
  · rintro (i|i) _ _ g
    · exact M.distinct g
    exact N.distinct g
  · rintro (i|i)
    · exact M.used i
    exact N.used i
  · rintro (i|i) _ _ g
    · exact M.turn g
    exact N.turn g
  · rintro (i|i) _ _ _ _ g l
    · exact M.polygon g l
    exact N.polygon g l
  rw [edges,Nat.card_sum]
  have vs := Set.ncard_union_add_ncard_inter S T
  have es := Set.ncard_union_add_ncard_inter (arrows P) (arrows Q)
  have := M.euler
  have := N.euler
  omega

/-- A path of positive length contributes two fewer darts than
twice its vertex count. The formula also handles disjoint paths. -/
theorem band [Finite V] {r : ℕ} (disk : e = 1)
    (paths : (arrows P ∩ arrows Q).ncard + 2*r = 2*(S ∩ T).ncard)
    (eq : n+1 = d+r) : Mesh (S ∪ T) (glue P Q) n :=
  h.join M N (by omega)

#print axioms left
#print axioms right
#print axioms cross
#print axioms link
#print axioms connected
#print axioms join
#print axioms band

end Joint
end GNRS.Depth
