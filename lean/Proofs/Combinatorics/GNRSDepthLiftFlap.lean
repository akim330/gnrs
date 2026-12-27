import Proofs.Combinatorics.GNRSDepthLiftDepth

/-!
# Flaps and adhesions under enlargement of the vertex set

In the relabeled graph, all extra vertices are isolated. Each
flap meeting a genuine label is the image of a unique original
flap. The rims also correspond, even for a bag that contains
extra vertices. Restrict the completed host after the relabeling.
-/

noncomputable section
open scoped Classical
namespace GNRS.Depth
open SimpleGraph Vortex

universe u
variable {V : Type u}

open Structure
variable {W : Type u} {G : SimpleGraph V} {H : SimpleGraph W} {η : V ↪ W}
  {S T C : Set V} {B D : Set W} {a g p k n : ℕ}

namespace Transport

theorem good [Finite W] (h : Admissible a g p k B H) (f : V ↪ W) :
    Admissible a g p k (f ⁻¹' B) (H.comap f) := by
  obtain ⟨Z,z,completed⟩ := h
  let j (x : ↥((f ⁻¹' B) \ (f ⁻¹' Z))) : ↥(B \ Z) :=
    ⟨f x,x.property.1,x.property.2⟩
  refine ⟨f ⁻¹' Z,?_,completed.subgraph j ?_ (fun _ _ e => e)⟩
  · rw [← Set.ncard_image_of_injective _ f.injective]
    exact (Set.ncard_le_ncard (Set.image_preimage_subset _ _)).trans z
  exact fun _ _ e => Subtype.ext (f.injective (congrArg Subtype.val e))

theorem flap (h : Flap G Set.univ (η ⁻¹' B) C) :
    Flap (G.map η) Set.univ B (η '' C) := by
  let f : G.induce C →g (G.map η).induce (η '' C) :=
    ⟨fun x => ⟨η x,x,x.property,rfl⟩,fun {_ _} e => (map_adj_apply (f := η)).mpr e⟩
  refine ⟨?_,h.conn.map f ?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨Set.mem_univ _,(h.sub hx).2⟩
  · rintro ⟨_,x,hx,rfl⟩
    exact ⟨⟨x,hx⟩,rfl⟩
  rintro _ ⟨x,hx,rfl⟩ y hy e
  obtain ⟨u,v,g,m,rfl⟩ := (map_adj η G _ _).mp e
  have eq := η.injective m
  subst u
  exact ⟨v,h.closed x hx v ⟨Set.mem_univ _,hy.2⟩ g,rfl⟩

theorem original (h : Flap (G.map η) Set.univ B D) {x : V} (hx : η x ∈ D) :
    ∃ C, Flap G Set.univ (η ⁻¹' B) C ∧ η '' C = D := by
  obtain ⟨C,f,hc⟩ := Flap.exists_mem (W := Set.univ) (B := η ⁻¹' B) G
    (show x ∈ Set.univ \ (η ⁻¹' B) from ⟨Set.mem_univ _,(h.sub hx).2⟩)
  have m : η x ∈ η '' C := ⟨x,hc,rfl⟩
  exact ⟨C,f,Set.Subset.antisymm ((flap f).subset h m hx) (h.subset (flap f) hx m)⟩

theorem reflect (h : Flap (G.map η) Set.univ B (η '' C)) :
    Flap G Set.univ (η ⁻¹' B) C := by
  obtain ⟨_,x,hx,rfl⟩ := h.nonempty
  obtain ⟨U,f,e⟩ := original h (Set.mem_image_of_mem η hx)
  exact Set.image_injective.mpr η.injective e ▸ f

theorem adhesion :
    rim (G.map η) B (η '' C) = η '' rim G (η ⁻¹' B) C := by
  ext a
  constructor
  · rintro ⟨m,_,⟨x,hx,rfl⟩,e⟩
    obtain ⟨u,v,g,rfl,b⟩ := (map_adj η G _ _).mp e
    have eq := η.injective b
    subst v
    exact ⟨u,⟨m,x,hx,g⟩,rfl⟩
  rintro ⟨u,⟨m,x,hx,g⟩,rfl⟩
  exact ⟨m,η x,⟨x,hx,rfl⟩,map_adj_apply.mpr g⟩

theorem clique (h : H.IsClique (η '' C)) : (H.comap η).IsClique C :=
  fun _ m _ k ne => h (Set.mem_image_of_mem η m) (Set.mem_image_of_mem η k) (η.injective.ne ne)

#print axioms good
#print axioms flap
#print axioms original
#print axioms reflect
#print axioms adhesion
#print axioms clique

end Transport
end GNRS.Depth
