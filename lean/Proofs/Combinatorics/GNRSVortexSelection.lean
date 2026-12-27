import Proofs.Combinatorics.GNRSVortexAuxiliary
import Proofs.Combinatorics.GNRSVortexCover

/-!
# Counting the selected pole paths

The ordinary starts of all paths to be retained in `sub:cut` of
`Papers/gnrs-article.tex` are the endpoints of the edges added to
the forest in completing a spanning tree or selected by the dual
construction. The former contribute exactly one edge fewer than
there are poles. Each edge contributes at most two paths. Repeated
endpoints are harmless.
-/

noncomputable section
open scoped Classical
namespace GNRS.Vortex.Forest
open SimpleGraph Sum Finset

variable {V P : Type*} [Fintype V] {G F : SimpleGraph V} {Y T : Set V}
  {l : V → V → ℝ} (A : Forest G F Y T l) (π : T → P)
  (B : SimpleGraph (Y ⊕ P)) (J : Set (Sym2 (Y ⊕ P)))

/-- All edges of the tree plus the residual set, excluding edges
already in the chosen forest. For valid residual data the two
sets in this union are disjoint. -/
def links : Set (Sym2 (Y ⊕ P)) := (B.edgeSet \ (A.poles π).graph.edgeSet) ∪ J

/-- Keep exactly the ordinary vertices incident to these edges
as starting points of paths toward the perimeter. -/
def keep : Finset Y := univ.filter fun x => ∃ e ∈ A.links π B J, inl x ∈ e

lemma mem_keep (x : Y) : x ∈ A.keep π B J ↔ ∃ e ∈ A.links π B J, inl x ∈ e := by
  simp [keep]

/-- Assign each pole to the connected component containing it.
The inverse sends a vertex class to its unique root. -/
def poleClass (p : P) : (A.poles π).graph.ConnectedComponent :=
  (A.poles π).graph.connectedComponentMk (inr p)

variable [Finite P]

theorem pole_bijective : Function.Bijective (A.poleClass π) := by
  constructor
  · intro p q h
    have he := ((A.poles π).reachable_iff _ _).mp (ConnectedComponent.exact h)
    rw [(A.poles π).root_self (A.up_pole π p), (A.poles π).root_self (A.up_pole π q)] at he
    exact inr.inj he
  · unfold Function.Surjective
    rw [ConnectedComponent.forall]
    rintro (x | p)
    · exact ⟨π (A.endpoint x), (ConnectedComponent.sound ((A.pole_connected π x _).mpr rfl)).symm⟩
    · exact ⟨p, rfl⟩

lemma count_poles : Nat.card (A.poles π).graph.ConnectedComponent = Nat.card P :=
  (Nat.card_congr (Equiv.ofBijective _ (A.pole_bijective π))).symm

/-- Subtract the forest and tree edge counts on the same vertex type. -/
theorem count_added (ho : (A.poles π).graph ≤ B) (ht : B.IsTree) :
    (B.edgeSet \ (A.poles π).graph.edgeSet).ncard = Nat.card P - 1 := by
  have h := (A.poles π).acyclic.ncard_edgeSet_add_card_connectedComponent
  rw [A.count_poles π] at h
  have hc := Set.ncard_sdiff_add_ncard_of_subset (edgeSet_mono ho)
  have ht' := ht.ncard_edgeSet_add_one
  omega

/-- Forgetting poles and identifying repeated endpoints cannot
increase the endpoint count. -/
lemma count_ends : (A.keep π B J).card ≤ 2 * (A.links π B J).ncard := by
  let := Fintype.ofFinite (A.links π B J)
  let E := (A.links π B J).toFinset
  have h : (A.keep π B J).card ≤ (E.biUnion Sym2.toFinset).card := by
    apply card_le_card_of_injOn inl _ Sum.inl_injective.injOn
    intro x hx
    obtain ⟨e, he, hv⟩ := (A.mem_keep π B J x).mp hx
    exact mem_biUnion.mpr ⟨e, Set.mem_toFinset.mpr he, Sym2.mem_toFinset.mpr hv⟩
  apply h.trans
  rw [Set.ncard_eq_toFinset_card', mul_comm]
  apply card_biUnion_le_card_mul
  intro e _
  rw [Sym2.card_toFinset]
  split <;> decide

theorem count_keep (ho : (A.poles π).graph ≤ B) (ht : B.IsTree) :
    (A.keep π B J).card ≤ 2 * (Nat.card P - 1 + J.ncard) := by
  apply (A.count_ends π B J).trans
  apply Nat.mul_le_mul_left
  rw [← A.count_added π B ho ht]
  exact Set.ncard_union_le _ _

/-- The ambient path bound also holds when the tree needs no
extra edges and the residual set is empty. -/
theorem cut_covered (ho : (A.poles π).graph ≤ B) (ht : B.IsTree) :
    Geodesic.Covered G l (2 * (Nat.card P - 1 + J.ncard)) (A.cut (A.keep π B J)) :=
  A.covered _ (A.count_keep π B J ho ht) (Set.Subset.refl _)

lemma cut_count (ho : (A.poles π).graph ≤ B) (ht : B.IsTree) :
    (A.cut (A.keep π B J) ∩ T).ncard ≤ 2 * (Nat.card P - 1 + J.ncard) :=
  (A.count_terminals _).trans (A.count_keep π B J ho ht)

#print axioms mem_keep
#print axioms pole_bijective
#print axioms count_poles
#print axioms count_added
#print axioms count_ends
#print axioms count_keep
#print axioms cut_covered
#print axioms cut_count

end GNRS.Vortex.Forest
