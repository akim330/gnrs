import Proofs.Combinatorics.GNRSFanBasic
import Mathlib.Data.Fintype.EquivFin

/-!
# Supplying the layer hypotheses by ordinary path cutsets

The cycles in Step 15 are used as connected vertex sets cutting off
the rim and the exterior of the prescribed interior. Take the component
of z after deleting one layer. Adding the layer gives the closed inner
side of the required separation.
-/

namespace GNRS.Fan
open SimpleGraph Set Disc

variable {V I : Type*} {G : SimpleGraph V} {z x y : V} {S Y J U C : Set V} {r : ℕ}

/-- Display a simple path of G within a given connected witness. -/
lemma path_within (via : Via G S x y) :
    ∃ q : G.Walk x y, q.IsPath ∧ ∀ v ∈ q.support, v ∈ S := by
  obtain ⟨R,sub,conn,a,b⟩ := via
  obtain ⟨p,hp⟩ := conn.exists_isPath ⟨x,a⟩ ⟨y,b⟩
  refine ⟨p.map (Embedding.induce R).toHom,hp.map Subtype.val_injective,?_⟩
  intro v hv
  change v ∈ (p.map (Embedding.induce R).toHom).support at hv
  rw [Walk.support_map] at hv
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp hv
  exact sub u.property

/-- Convert the path condition for one layer to the closed and open
side conditions. Vertices outside the component of z that lie in the
interior can remain on the far side. -/
lemma layer_separation (zin : z ∉ C) (rim : Disjoint C Y) (sub : C ⊆ J)
    (cut : ∀ v, v ∈ Y ∨ v ∉ insert z (J \ U) → ∀ q : G.Walk z v, q.IsPath →
      ∃ u ∈ q.support, u ∈ C) :
    ∃ D E : Set V, Grid.Separation G D E ∧ C = D ∩ E ∧
      z ∈ D \ E ∧ Y ⊆ E \ D ∧ D ⊆ insert z J ∧ D \ E ⊆ insert z (J \ U) := by
  let R := part G Cᶜ z
  have root : z ∈ R := mem_part G zin
  have off : R ⊆ Cᶜ := part_sub G _ _
  have safe (v : V) (hv : v ∈ R) : v ∉ Y ∧ v ∈ insert z (J \ U) := by
    obtain ⟨q,hq,inside⟩ := path_within (show Via G Cᶜ z v from hv)
    have avoid : ¬ (v ∈ Y ∨ v ∉ insert z (J \ U)) := by
      intro bad
      obtain ⟨u,hu,hit⟩ := cut v bad q hq
      exact inside u hu hit
    exact ⟨fun hy => avoid (.inl hy),by_contra fun h => avoid (.inr h)⟩
  refine ⟨C ∪ R,Rᶜ,⟨?_,?_⟩,?_,⟨.inr root,not_not.mpr root⟩,?_,?_,?_⟩
  · rw [union_assoc,union_compl_self,union_univ]
  · intro u hu v hv adj
    have ur : u ∈ R := not_not.mp hu.2
    have vc : v ∉ C := fun h => hv.2 (.inl h)
    exact hv.1 (part_closed ur vc adj)
  · ext v
    exact ⟨fun h => ⟨.inl h,fun r => off r h⟩,fun h => h.1.resolve_right h.2⟩
  · intro y hy
    have nr : y ∉ R := fun h => (safe y h).1 hy
    exact ⟨nr,fun h => nr (h.resolve_left (Set.disjoint_right.mp rim hy))⟩
  · rintro v (hc | hr)
    · exact .inr (sub hc)
    exact insert_subset_insert sdiff_subset (safe v hr).2
  · exact fun v hv => (safe v (not_not.mp hv.2)).2

/-- Any r members of a sufficiently large family of disjoint cutsets
with at least r spokes each give the Step 15 layers. -/
theorem Layers.of_cuts [Fintype I] (C : I → Set V) (many : r ≤ Fintype.card I)
    (apart : Pairwise fun i j => Disjoint (C i) (C j))
    (conn : ∀ i, (G.induce (C i)).Connected)
    (spokes : ∀ i, ∃ m : ℕ, r ≤ m ∧ Grid.Linkage G Y (C i) m)
    (zin : ∀ i, z ∉ C i) (rim : ∀ i, Disjoint (C i) Y) (sub : ∀ i, C i ⊆ J)
    (cut : ∀ i v, v ∈ Y ∨ v ∉ insert z (J \ U) → ∀ q : G.Walk z v, q.IsPath →
      ∃ u ∈ q.support, u ∈ C i) : Layers G z Y J U r := by
  obtain ⟨f⟩ : Nonempty (Fin r ↪ I) :=
    Function.Embedding.nonempty_of_card_le ((Fintype.card_fin r).le.trans many)
  exact ⟨C ∘ f,fun _ _ ne => apart (f.injective.ne ne),fun i =>
    ⟨conn (f i),spokes (f i),
      layer_separation (zin (f i)) (rim (f i)) (sub (f i)) (cut (f i))⟩⟩

#print axioms path_within
#print axioms layer_separation
#print axioms Layers.of_cuts
end GNRS.Fan
