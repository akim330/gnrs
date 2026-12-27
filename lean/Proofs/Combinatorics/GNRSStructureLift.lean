import Proofs.Combinatorics.GNRSStructureLocal

/-!
# Transporting a local piece back into the ambient graph

Apply the structural statement to an ordinary connected graph on
the subtype of the region. Its answer is transported along the
inclusion. This is an induced graph throughout, so every flap in the
ambient region pulls back to an actual component in the local input.
-/

noncomputable section
namespace GNRS.Structure
open SimpleGraph

universe u
variable {V U : Type u} {G H : SimpleGraph V} {W X B C : Set V}
  {q a g p w : ℕ}

/-- Pushing forward along an injection preserves the residual
condition, including the exceptional-set bound. -/
lemma Admissible.image (h : Admissible a g p w B H) (i : V ↪ U) :
    Admissible a g p w (i '' B) (H.map i) := by
  obtain ⟨Z,size,done⟩ := h
  refine ⟨i '' Z,by rw [Set.ncard_image_of_injective _ i.injective]; exact size,?_⟩
  have lift (x : ↥((i '' B) \ (i '' Z))) : ∃ y : ↥(B \ Z), i y = x.val := by
    obtain ⟨v,b,e⟩ := x.property.1
    exact ⟨⟨v,b,fun z => x.property.2 ⟨v,z,e⟩⟩,e⟩
  choose f eq using lift
  apply done.subgraph f
  · intro x y e
    exact Subtype.ext ((eq x).symm.trans (e.symm ▸ eq y))
  intro x y e
  change H.Adj (f x).val (f y).val
  rw [← map_adj_apply (f := i),eq x,eq y]
  exact e

/-- Pull a flap back along the inclusion of the region. -/
lemma Flap.preimage {B : Set W} (h : Flap G W (Subtype.val '' B) C) :
    Flap (G.induce W) Set.univ B (Subtype.val ⁻¹' C) := by
  let f : G.induce C →g (G.induce W).induce (Subtype.val ⁻¹' C) :=
    ⟨fun x => ⟨⟨x.val,(h.sub x.property).1⟩,x.property⟩,fun {_ _} e => e⟩
  refine ⟨fun x m => ⟨Set.mem_univ _,fun b => (h.sub m).2 ⟨x,b,rfl⟩⟩,
    h.conn.map f ?_,?_⟩
  · exact fun x => ⟨⟨x.val.val,x.property⟩,rfl⟩
  intro x hx y hy e
  refine h.closed x hx y ⟨y.property,?_⟩ e
  rintro ⟨u,b,d⟩
  exact hy.2 (Subtype.val_injective d ▸ b)

/-- All neighbors of the lifted component in the ambient bag
come from the local rim. -/
lemma Flap.rim_image {B : Set W} (h : Flap G W (Subtype.val '' B) C) :
    rim G (Subtype.val '' B) C ⊆ Subtype.val '' rim (G.induce W) B (Subtype.val ⁻¹' C) := by
  rintro _ ⟨⟨v,b,rfl⟩,x,c,e⟩
  exact ⟨v,⟨b,⟨x,(h.sub c).1⟩,c,e⟩,rfl⟩

/-- Transport the chosen graph and all four local conditions. -/
theorem LocalPiece.lift [Finite V] {B : Set W} {H : SimpleGraph W}
    (b : LocalPiece (G.induce W) Set.univ (Subtype.val ⁻¹' X) q a g p w B H) :
    ∃ A F, LocalPiece G W X q a g p w A F := by
  let i : W ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
  refine ⟨Subtype.val '' B,H.map i,⟨?_,?_,b.good.image i,?_⟩⟩
  · rintro _ ⟨x,_,rfl⟩
    exact x.property
  · rintro _ ⟨x,bx,rfl⟩ _ ⟨y,by',rfl⟩ e
    exact (map_adj_apply (G := H) (f := i)).mpr (b.covers x bx y by' e)
  intro C c
  obtain ⟨clique,size,few⟩ := b.joins _ c.preimage
  refine ⟨?_,?_,?_⟩
  · intro x hx y hy ne
    obtain ⟨u,hu,rfl⟩ := c.rim_image hx
    obtain ⟨v,hv,rfl⟩ := c.rim_image hy
    exact (map_adj_apply (G := H) (f := i)).mpr
      (clique hu hv (fun d => ne (congrArg Subtype.val d)))
  · refine (Set.ncard_le_ncard c.rim_image).trans ?_
    rw [Set.ncard_image_of_injective _ Subtype.val_injective]
    exact size
  · have sub : C ⊆ W := fun _ hx => (c.sub hx).1
    rw [Large.count,Set.image_preimage_eq_iff.mpr (by rw [Subtype.range_coe]; exact sub)] at few
    exact few

#print axioms Admissible.image
#print axioms Flap.preimage
#print axioms Flap.rim_image
#print axioms LocalPiece.lift

end GNRS.Structure
