module

public import Proofs.Combinatorics.GNRSStripGaps

/-!
# Reinstating a charged vertex reconnects the opposite gaps

For a bypass through one charged vertex, both arms lie in the two
outer windows. In particular, all other vertices survive the chosen
compression, avoid its patch, and avoid every deleted vertex.
The approach to each endpoint contains the complete prescribed
terminal leg, so the witness works on all of the protected rows.
-/

@[expose] public section

noncomputable section
namespace GNRS.Strip
open SimpleGraph Disc Flat Set List

variable {V : Type*} {G : SimpleGraph V} {S R : Set V}
    {p w h₀ k n d c q t v r u : ℕ} {U : Channel G n d}
    {M : Belt G S p w h₀ k} {m : Marks M R} {W : Blocks w q}
    {i : Fin q} {A B L : List V} {z : V}
    {Z : Finset V} {d₀ : Corners V} {D T : Set V}
    {X Y : List V} {F : Set (List V)}

/-- The path in the original graph, including the vertex being reinstated. -/
theorem Charged.crossing (h : Charged m W Z i t v d₀ D T X Y F) (g : Gaps m W i d₀ L A B)
    (b : Bypass U c m W Z i u z) (hz : z ∈ M.pay W Z i) (depth : u+r < c) :
    ∃ P, Line G b.start b.finish P ∧ b.start ∈ B ∧ b.finish ∈ A ∧
      nodes P ⊆ S ∧ nodes P ∩ R = {b.start,b.finish} ∧
      nodes P ∩ (M.pay W Z i : Set V) = {z} ∧
      Disjoint (nodes P) (T ∪ ((S \ (M.pay W Z i : Set V)) \ D)) ∧
      nodes P ⊆ insert z (D \ T) ∧
      (U.leg (c-r) c b.left.lane).reverse <+: P ∧ U.leg (c-r) c b.right.lane <:+ P := by
  obtain ⟨P,path,eq,left,right⟩ := b.line depth
  have uniq : b.support ∩ (M.pay W Z i : Set V) = {z} :=
    Set.Subset.antisymm ((Set.inter_subset_inter_right _ (M.paid W Z i)).trans
      b.unique.subset) (Set.singleton_subset_iff.mpr ⟨b.mem,hz⟩)
  have off := b.avoids.mono_right h.inside
  refine ⟨P,path,g.before _ b.early _ b.left.inc _,g.after _ b.late _ b.right.inc _,?_⟩
  rw [eq]
  refine ⟨b.place,b.ends,uniq,off,?_,left,right⟩
  intro y hy
  by_cases e : y = z
  · exact .inl e
  have live : y ∉ M.pay W Z i := fun a => e (uniq.subset ⟨hy,a⟩)
  have gone := Set.disjoint_left.mp off hy
  exact .inr ⟨by_contra fun a => gone (.inr ⟨⟨b.place hy,live⟩,a⟩),fun a => gone (.inl a)⟩
end GNRS.Strip
