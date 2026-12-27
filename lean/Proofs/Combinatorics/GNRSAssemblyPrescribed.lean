import Proofs.Combinatorics.GNRSAssemblyApices
import Proofs.Combinatorics.GNRSAssemblyProduct
import Proofs.Combinatorics.GNRSAssemblyTheorem
import Proofs.Combinatorics.GNRSCliqueTree

/-!
# Prescribed heights under repeated assembly

The all-reweightings hypothesis on the cores forces a uniform clique
exclusion. It bounds both the actual adhesions and the padding losses
for every new choice of lengths. Thus the prescribed-height property
is closed under these trees of pieces, with a factor depending only on
the core factor and the allowed number of exceptions in each piece.

This is a corollary of `assembly`. The original theorem still permits
using better numerical bounds on the adhesions and on the padding of a
particular metric.
-/

noncomputable section
open scoped Classical
namespace GNRS.Assembly
open SimpleGraph Problem

universe u
variable {V : Type u} {G : SimpleGraph V} {n k b m r : ℕ} {T : Decomposition G n}
  {P : Pieces T k} {β : ℝ}

namespace Pieces

/-- Use the singleton branch at each vertex of the input clique before
any edges are deleted. -/
lemma input_minor (P : Pieces T k) (i : Fin (n+1)) (ne : i ≠ 0) :
    Minor (⊤ : SimpleGraph (T.input i)) (P.piece i) := by
  let f (x : T.input i) : T.bag i := ⟨x.val, ((Decomposition.input_iff ne).mp x.property).1⟩
  have inj : Function.Injective f :=
    fun _ _ h => Subtype.ext (congrArg (fun z : T.bag i => z.val) h)
  refine ⟨fun x => {f x}, fun _ => Connected.of_subsingleton, ?_, ?_⟩
  · intro x y hxy
    exact Set.disjoint_singleton.mpr (inj.ne hxy)
  · intro x y edge
    exact ⟨f x,rfl,f y,rfl,P.clique i ne i (.inl rfl) (f x) (f y)
      x.property y.property (inj.ne edge.ne)⟩

/-- A loose adhesion bound can be replaced by a uniform bound from
the pieces. The root has empty input and needs no clique witness. -/
lemma input_bound [Fintype V] (P : Pieces T k)
    (ex : ∀ i, ¬ Minor (⊤ : SimpleGraph (Fin r)) (P.piece i)) (i : Fin (n+1)) :
    (T.input i).ncard ≤ r := by
  by_cases ne : i = 0
  · simp [Decomposition.input,ne]
  exact ((P.input_minor i ne).card_lt (ex i)).le

/-- A distinct choice of exceptional vertices may be used at each bag.
At most one branch is lost for each exceptional vertex. -/
theorem Cores.pieces_exclude [Fintype V] (cores : P.Cores b β)
    (hb : 0 < β) (large : 3 < β * m) (i : Fin (n+1)) :
    ¬ Minor (⊤ : SimpleGraph (Fin (Cube.order m + b))) (P.piece i) := by
  obtain ⟨Z,size,core⟩ := cores i
  exact Minor.add_apices size (Cube.excludes_components core hb large)

/-- The same excluded order works on the final graph for all weights. -/
theorem Cores.excludes [Fintype V] (cores : P.Cores b β)
    (hb : 0 < β) (large : 3 < β * m) :
    ¬ Minor (⊤ : SimpleGraph (Fin (Cube.order m + b))) G :=
  P.excludes (cores.pieces_exclude hb large)

#print axioms input_minor
#print axioms input_bound
#print axioms Cores.pieces_exclude
#print axioms Cores.excludes

end Pieces

/-- Uniform closure under assembly, with no separate padding hypothesis.
The factor is chosen before even the supplied bound on the adhesions,
and applies to all positive reweightings of every qualifying host. -/
theorem assembly_prescribed (b : ℕ) {β : ℝ} (hb : 0 < β) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧
      ∀ (V : Type u) [Fintype V] (G : SimpleGraph V), G.Connected →
      ∀ (n k : ℕ) (T : Decomposition G n) (P : Pieces T k), P.Cores b β → Prescribed G c := by
  obtain ⟨m,hm⟩ := exists_nat_gt (3 / β)
  have large : 3 < β * m := by rw [mul_comm]; exact (div_lt_iff₀ hb).mp hm
  let r := Cube.order m + b
  obtain ⟨c,pos,le,works⟩ := assembly.on_pieces r r b hb
  refine ⟨c,pos,le,?_⟩
  intro V _ G gc n k T P cores
  -- Only the size certificate changes. In particular all the old
  -- exceptional sets and their componentwise laws remain valid.
  let Q : Pieces T r := ⟨P.piece,P.carries,P.meets,
    P.input_bound (cores.pieces_exclude hb large),P.clique⟩
  exact works V G gc (cores.excludes hb large) n T Q cores

/-- In particular, repeated clique sums of pieces with a common height
factor have a common height factor. No bound on the order of the joining
cliques has to be given. The pieces are tested before deletions. -/
theorem clique_sums {β : ℝ} (hb : 0 < β) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧
      ∀ (V : Type u) [Fintype V] (G : SimpleGraph V), G.Connected →
      ∀ (n k : ℕ) (T : Decomposition G n) (P : Pieces T k),
        (∀ i, Prescribed (P.piece i) β) → Prescribed G c := by
  obtain ⟨c,pos,le,works⟩ := assembly_prescribed 0 hb
  refine ⟨c,pos,le,?_⟩
  intro V _ G gc n k T P laws
  apply works V G gc n k T P
  intro i
  -- Removing the empty set changes the vertex type to a subtype.
  exact ⟨∅,by simp,(laws i).componentwise.subgraph Subtype.val
    Subtype.val_injective (fun _ _ e => e)⟩

/-- When the bags themselves have size at most `b`, every vertex can
be declared exceptional. The residual graphs then have no components.
This gives a family with no metric or component hypotheses to supply. -/
theorem bounded_pieces (b : ℕ) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧
      ∀ (V : Type u) [Fintype V] (G : SimpleGraph V), G.Connected →
      ∀ (n k : ℕ) (T : Decomposition G n) (_ : Pieces T k),
        (∀ i, (T.bag i).ncard ≤ b) → Prescribed G c := by
  obtain ⟨c,pos,le,works⟩ := assembly_prescribed b zero_lt_one
  refine ⟨c,pos,le,?_⟩
  intro V _ G gc n k T P size
  apply works V G gc n k T P
  intro i
  refine ⟨Set.univ,by rw [Set.ncard_univ,Nat.card_coe_set_eq]; exact size i,?_⟩
  intro C
  obtain ⟨x⟩ := C.connected_toSimpleGraph.nonempty
  exact (x.val.property (Set.mem_univ _)).elim

#print axioms assembly_prescribed
#print axioms clique_sums
#print axioms bounded_pieces
end GNRS.Assembly
