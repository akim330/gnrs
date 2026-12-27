import Proofs.Combinatorics.GNRSLocalRows

/-!
# Interface for the radial cut theorem

This file states the input to §3 of `Papers/gnrs-article.tex`
(`lem:radial`, `eq:variation`). It does not prove the existence of
these laws. The directed variation estimate concerns a union over
the entire directed ball. The vertex witnessing a drop is allowed
to depend on the row.

For a combinatorial sufficient target we use the two ordinary
forbidden minor models, with no embedding supplied. The general
predicate `RadialLaw` is independent of any choice of planar model.
-/

noncomputable section
open scoped Classical
namespace GNRS.Trace
open SimpleGraph Problem Assembly

variable {V : Type*}

/-- The cost of rows admitting at least one downward crossing from
the specified center in the directed ball, counting a row only once. -/
def DirectedVariation (L : Law V) (d : V → V → ℝ) (H : V → ℝ)
    (T : Set V) (K : ℝ) : Prop :=
  ∀ x ∈ T, ∀ r : ℝ, 0 ≤ r →
    (∑ i, if L.bit i x = true ∧ ∃ y ∈ T, L.bit i y = false ∧ d x y + H x - H y ≤ r
      then L.w i else 0) ≤ K * r

/-- The same graph can receive any positive symmetric lengths. Use
the same law everywhere for the resulting root distance. -/
def RadialLaw (G : SimpleGraph V) (β K : ℝ) : Prop :=
  G.Connected → ∀ (l : V → V → ℝ), Lengths G l → ∀ o : V, ∃ L : Law V,
    (∀ x y, L.oneMass x - L.oneMass y = distance G l o x - distance G l o y) ∧
    (∀ x y, L.cost x y ≤ distance G l x y) ∧
    (∀ x y, β * distance G l x y ≤ L.cost x y) ∧
    DirectedVariation L (distance G l) (distance G l o) Set.univ K

/-- A sufficient combinatorial input class for the planar part. No
topological equivalence theorem is assumed by this definition. -/
def TwoExcluded (G : SimpleGraph V) : Prop :=
  ¬ Minor (⊤ : SimpleGraph (Fin 5)) G ∧
  ¬ Minor (completeBipartiteGraph (Fin 3) (Fin 3)) G

universe u

/-- Independent work item. Both constants precede the graph, lengths
and root. The manuscript gives six for the second constant, though
the proof using this interface only needs an absolute finite bound. -/
def PlanarRadial : Prop :=
  ∃ β K : ℝ, 0 < β ∧ β ≤ 1 ∧ 1 ≤ K ∧
    ∀ (W : Type u) [Fintype W] (F : SimpleGraph W), TwoExcluded F → RadialLaw F β K

#print axioms DirectedVariation
#print axioms RadialLaw
#print axioms TwoExcluded
#print axioms PlanarRadial

end GNRS.Trace
