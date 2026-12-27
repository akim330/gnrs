import Proofs.Combinatorics.GNRSStructureRecursive

/-!
# Well-linkedness of the remaining requests

A failure of well-linkedness gives strict inequalities on both
closed sides, hence a proper split. Test this first in the current
region. This also implies the same inequalities after adding all
outside vertices and edges back to the original graph. No artificially
completed edges of any ancestor are used.
-/

noncomputable section
namespace GNRS.Structure.Large
open SimpleGraph

variable {V : Type*} [Finite V] {G : SimpleGraph V} {W X : Set V} {k : ℕ}
  (h : Large G W X k)

include h in
/-- The inequality holds even without the lower bound on the
request size in the well-linkedness definition. -/
theorem linked {L R : Set V} (cover : L ∪ R = W)
    (apart : ∀ x ∈ L \ R, ∀ y ∈ R \ L, ¬ G.Adj x y) :
    (X ∩ L).ncard ≤ (L ∩ R).ncard ∨ (X ∩ R).ncard ≤ (L ∩ R).ncard := by
  by_contra! high
  refine h.no_split L R ⟨cover,apart,?_,?_,high.1.le,high.2.le⟩
  · obtain ⟨x,hx,nx⟩ := Set.sdiff_nonempty_of_ncard_lt_ncard high.1
    exact ⟨x,hx.2,fun hr => nx ⟨hx.2,hr⟩⟩
  obtain ⟨x,hx,nx⟩ := Set.sdiff_nonempty_of_ncard_lt_ncard high.2
  exact ⟨x,hx.2,fun hl => nx ⟨hl,hx.2⟩⟩

include h in
/-- The original graph also contains a well-linked set of the
target size. This direction only uses restriction of separations. -/
theorem ambient : Grid.WellLinked G X := by
  intro A B sep _
  have cover : (W ∩ A) ∪ (W ∩ B) = W := by
    rw [← Set.inter_union_distrib_left,sep.cover,Set.inter_univ]
  have apart : ∀ x ∈ (W ∩ A) \ (W ∩ B), ∀ y ∈ (W ∩ B) \ (W ∩ A), ¬ G.Adj x y :=
    fun x hx y hy => sep.apart x ⟨hx.1.2,fun b => hx.2 ⟨hx.1.1,b⟩⟩
      y ⟨hy.1.2,fun a => hy.2 ⟨hy.1.1,a⟩⟩
  have bound : ((W ∩ A) ∩ (W ∩ B)).ncard ≤ (A ∩ B).ncard :=
    Set.ncard_le_ncard (fun _ z => ⟨z.1.2,z.2.2⟩)
  have test := h.linked cover apart
  rw [← Set.inter_assoc,← Set.inter_assoc X,Set.inter_eq_self_of_subset_left h.sub] at test
  exact test.imp (·.trans bound) (·.trans bound)

omit [Finite V] in
/-- Cardinalities in a subtype can be computed using its ambient
image. This identity keeps the same separator order on both sides. -/
lemma count (A : Set W) :
    ((Subtype.val ⁻¹' X : Set W) ∩ A).ncard = (X ∩ (Subtype.val '' A)).ncard := by
  rw [← Set.ncard_image_of_injective _ (Subtype.val_injective (p := (· ∈ W))),
    Set.image_preimage_inter]

include h in
/-- The local form needed by the controlled grid theorem. -/
theorem induced : Grid.WellLinked (G.induce W) (Subtype.val ⁻¹' X) := by
  intro A B sep _
  have cover : (Subtype.val '' A) ∪ (Subtype.val '' B) = W := by
    rw [← Set.image_union,sep.cover,Set.image_univ,Subtype.range_coe]
  have apart : ∀ x ∈ (Subtype.val '' A) \ (Subtype.val '' B),
      ∀ y ∈ (Subtype.val '' B) \ (Subtype.val '' A), ¬ G.Adj x y := by
    rintro _ ⟨⟨x,hx,rfl⟩,b⟩ _ ⟨⟨y,hy,rfl⟩,a⟩
    exact sep.apart x ⟨hx,fun i => b ⟨x,i,rfl⟩⟩ y ⟨hy,fun i => a ⟨y,i,rfl⟩⟩
  have test := h.linked cover apart
  rw [← Set.image_inter Subtype.val_injective,
    Set.ncard_image_of_injective _ Subtype.val_injective] at test
  rw [count,count]
  exact test

omit [Finite V] in
include h in
lemma request_size : (Subtype.val ⁻¹' X : Set W).ncard = k := by
  rw [Set.ncard_preimage_of_injective_subset_range Subtype.val_injective
    (by rw [Subtype.range_coe]; exact h.sub)]
  exact h.full

#print axioms linked
#print axioms ambient
#print axioms count
#print axioms induced
#print axioms request_size

end GNRS.Structure.Large
