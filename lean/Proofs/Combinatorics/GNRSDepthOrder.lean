import Proofs.Combinatorics.GNRSDepthComponents

/-!
# Connected occurrences in every compatible order graph

Take a graph that contains every successive pair in the linear
order. Intervals induce connected subgraphs. A map from sites to
an arbitrary graph preserves this conclusion when it carries
successive pairs to adjacent vertices. This permits different
poles to use disjoint orders in a common graph of flags.
-/

noncomputable section
open scoped Classical
namespace GNRS.Depth
open SimpleGraph Grid

universe u
variable {V : Type u} {G : SimpleGraph V} {A B C D S T X Y : Set V}
  {n k t r : ℕ} {rim : Fin n → V}


namespace Torso
variable (U : Torso G rim k) {x y : V} {i j b : Fin n}


variable (M : SimpleGraph (Fin n)) (step : ∀ i j : Fin n, i.val + 1 = j.val → M.Adj i j)
include step

theorem forward {j : Fin n} (hi : x ∈ U.bag i) (hj : x ∈ U.bag j) (ij : i ≤ j) :
    (M.induce {s | x ∈ U.bag s}).Reachable ⟨i,hi⟩ ⟨j,hj⟩ := by
  by_cases same : i = j
  · subst j
    exact .rfl
  have lt : i.val < j.val := (show i < j from lt_of_le_of_ne ij same)
  let b : Fin n := ⟨j.val - 1, by omega⟩
  have ib : i ≤ b := by change i.val ≤ j.val - 1; omega
  have bj : b < j := by change j.val - 1 < j.val; omega
  have hb := U.interval ib bj.le hi hj
  have endStep : (M.induce {s | x ∈ U.bag s}).Adj ⟨b,hb⟩ ⟨j,hj⟩ :=
    step b j (by change j.val - 1 + 1 = j.val; omega)
  exact (forward hi hb ib).trans endStep.reachable
termination_by j.val
decreasing_by exact bj

/-- The occurrence condition used with linear and cyclic orders. -/
theorem occurs (hx : x ∈ U.T) : (M.induce {s | x ∈ U.bag s}).Connected := by
  have : Nonempty ↥{s | x ∈ U.bag s} := ⟨⟨_,U.cover x hx⟩⟩
  refine ⟨?_⟩
  rintro ⟨i,hi⟩ ⟨j,hj⟩
  rcases le_total i j with le | ge
  · exact U.forward M step hi hj le
  · exact (U.forward M step hj hi ge).symm

omit step in
/-- Embed the sites in the order graph of a wider construction.
No assumption is made on edges outside this sequence of sites. -/
theorem mapped {Y : Type*} (J : SimpleGraph Y) (site : Fin n → Y)
    (follow : ∀ i j : Fin n, i.val + 1 = j.val → J.Adj (site i) (site j))
    (hx : x ∈ U.T) : (J.induce (site '' {s | x ∈ U.bag s})).Connected := by
  let A := {s | x ∈ U.bag s}
  let L := J.comap site
  have connected : (L.induce A).Connected := U.occurs L follow hx
  let map : L.induce A →g J.induce (site '' A) :=
    ⟨fun i => ⟨site i,⟨_,i.property,rfl⟩⟩,fun e => e⟩
  apply connected.map map
  rintro ⟨_,i,hi,rfl⟩
  exact ⟨⟨i,hi⟩,rfl⟩

#print axioms forward
#print axioms occurs
#print axioms mapped

end Torso
end GNRS.Depth
