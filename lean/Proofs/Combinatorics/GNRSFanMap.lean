import Proofs.Combinatorics.GNRSFanBasic

/-!
# Moving linkages between the graphs of Step 15

The separator is found after deleting the apex. Its far side is thus
a subset of a subtype. To return to the original vertex type, map all
the paths by the same injective graph homomorphism. This preserves
their simplicity and their disjointness, including at the two ends.
-/

namespace GNRS.Fan
open SimpleGraph Set

variable {V : Type*} {G : SimpleGraph V} {S T X Y : Set V} {m : ℕ}

/-- Transport a linkage along an injective graph map which takes
each of the two terminal sets into its prescribed new set. -/
private lemma map_linkage {W : Type*} {H : SimpleGraph W} {X' Y' : Set W}
    (h : Grid.Linkage G X Y m) (f : G →g H) (inj : Function.Injective f)
    (src : MapsTo f X X') (dst : MapsTo f Y Y') : Grid.Linkage H X' Y' m := by
  obtain ⟨a,b,p,ends,apart⟩ := h
  refine ⟨f ∘ a,f ∘ b,fun i => (p i).map f,?_,?_⟩
  · intro i
    exact ⟨src (ends i).1,dst (ends i).2.1,(ends i).2.2.map inj⟩
  · intro i j ne x hi hj
    rw [Walk.support_map] at hi hj
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hi
    obtain ⟨v,hv,eq⟩ := List.mem_map.mp hj
    exact apart i j ne u hu (inj eq ▸ hv)

namespace Inside

/-- Forget the vertex restriction. -/
lemma ambient (h : Inside G S X Y m) : Grid.Linkage G X Y m :=
  map_linkage h (Embedding.induce S).toHom Subtype.val_injective
    (fun _ hv => hv) (fun _ hv => hv)

/-- Enlarge the region where the paths can run. -/
lemma mono (h : Inside G S X Y m) (sub : S ⊆ T) : Inside G T X Y m :=
  map_linkage h (G.induceHomOfLE sub).toHom (G.induceHomOfLE sub).injective
    (fun _ hv => hv) (fun _ hv => hv)

/-- Exchange the terminal sets without changing any path support. -/
lemma reverse (h : Inside G S X Y m) : Inside G S Y X m := by
  obtain ⟨a,b,p,ends,apart⟩ := h
  refine ⟨b,a,fun i => (p i).reverse,?_,?_⟩
  · intro i
    exact ⟨(ends i).2.1,(ends i).1,(ends i).2.2.reverse⟩
  · intro i j ne x hi hj
    rw [Walk.support_reverse,List.mem_reverse] at hi hj
    exact apart i j ne x hi hj

/-- A linkage on the far side B of a cut in G[S] becomes a linkage
on its exact image in G. Its starts may be viewed in any set X
containing the image of C. -/
lemma lift {B C : Set S}
    (h : Inside (G.induce S) B C (Subtype.val ⁻¹' Y) m)
    (sub : Subtype.val '' C ⊆ X) : Inside G (Subtype.val '' B) X Y m := by
  let f : G.induce S →g G := (Embedding.induce S).toHom
  have inside : MapsTo f B (Subtype.val '' B) := mapsTo_image Subtype.val B
  have inj : InjOn f B := Subtype.val_injective.injOn
  exact map_linkage h (induceHom f inside) (induceHom_injective f inside inj)
    (fun v hv => sub ⟨v.val,hv,rfl⟩) (fun _ hv => hv)

#print axioms map_linkage
#print axioms ambient
#print axioms mono
#print axioms reverse
#print axioms lift

end Inside
end GNRS.Fan
