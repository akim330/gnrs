import Proofs.Combinatorics.GNRSVortexShortest
import Proofs.Combinatorics.GNRSGeodesicDeletion

/-!
# Deleting the vertices on a bounded set of perimeter routes

The selected ordinary paths in `sub:cut` of
`Papers/gnrs-article.tex` give exactly the kind of ambient cover
used by `Geodesic.prescribed`. Every deleted perimeter vertex is a
chosen endpoint of a spoke. The set of such vertices has cardinality
at most the number of selected paths, regardless of their overlaps.
-/

noncomputable section
open scoped Classical
namespace GNRS.Vortex.Forest
open SimpleGraph Problem Finset

variable {V : Type*} [Fintype V] {G F : SimpleGraph V} {Y T Z : Set V}
  {l : V → V → ℝ} (A : Forest G F Y T l) (S : Finset Y) {s : ℕ}

/-- True vertices on the union of selected paths toward the perimeter. -/
def cut : Set V := {v | ∃ x ∈ S, v ∈ (A.path x).support}

lemma starts {x : Y} (hx : x ∈ S) : (x : V) ∈ A.cut S :=
  ⟨x, hx, (A.path x).start_mem_support⟩

lemma cut_subset : A.cut S ⊆ Y := by
  rintro _ ⟨x, _, hv⟩
  exact A.inside_path x hv

/-- Once the union contains a vertex, it contains the rest of that
vertex's route to the perimeter as well. -/
lemma closed {x : Y} (hx : (x : V) ∈ A.cut S) {v : V}
    (hv : v ∈ (A.path x).support) : v ∈ A.cut S := by
  obtain ⟨y, hy, hx⟩ := hx
  obtain ⟨z, hz, he⟩ := (A.support y x).mp hx
  obtain rfl := Subtype.ext he
  obtain ⟨w, hw, rfl⟩ := (A.support _ v).mp hv
  exact ⟨y, hy, (A.support _ _).mpr ⟨w, (A.tree.suffix hz).support_subset hw, rfl⟩⟩

theorem cut_terminals :
    A.cut S ∩ T = (fun x : Y => (A.tree.root x : V)) '' (S : Set Y) := by
  ext v
  constructor
  · rintro ⟨⟨x, hx, hv⟩, ht⟩
    exact ⟨x, hx, (A.terminal_on_path x hv ht).symm⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx, (A.path x).end_mem_support⟩, A.root_mem x⟩

lemma count_terminals : (A.cut S ∩ T).ncard ≤ S.card := by
  rw [A.cut_terminals]
  exact (Set.ncard_image_le (Finset.finite_toSet _)).trans_eq (Set.ncard_coe_finset _)

/-- Pad a bounded list by any root path, including when the selected
set itself is empty. The `Geodesic.Covered` target allows repetitions. -/
theorem covered (hs : S.card ≤ s) (sub : Z ⊆ A.cut S) :
    Geodesic.Covered G l s Z := by
  obtain ⟨v⟩ := A.connected.nonempty
  obtain ⟨z, _⟩ := A.nearest.hit v
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card S ≤ Fintype.card (Fin s) by simpa using hs)
  let a : Fin s → Y := Function.extend e Subtype.val (fun _ => ⟨z, A.inside z.property⟩)
  have he (x : S) : a (e x) = x.val := e.injective.extend_apply _ _ x
  refine ⟨fun i => a i, fun i => A.tree.root (a i), fun i => A.path (a i),
    fun i => A.path_min (a i), ?_⟩
  intro u hu
  obtain ⟨x, hx, h⟩ := sub hu
  refine ⟨e ⟨x, hx⟩, ?_⟩
  change u ∈ (A.path (a (e ⟨x, hx⟩))).support
  exact (congrArg (fun y => u ∈ (A.path y).support) (he ⟨x, hx⟩)).mpr h

#print axioms starts
#print axioms cut_subset
#print axioms closed
#print axioms cut_terminals
#print axioms count_terminals
#print axioms covered

end GNRS.Vortex.Forest
