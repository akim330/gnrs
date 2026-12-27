import Proofs.Combinatorics.GNRSAssemblyCoreReplace
import Proofs.Combinatorics.GNRSAssemblyDirect

/-!
# Constructing the local core law on the full tree

Section 7 of `Papers/gnrs-article.tex`. Supply the centered scalar for
each piece and each 2-Lipschitz input. A bag can only request its scalar
after receiving a table from the parent and choosing slots with common
order. Use flatness on the restored clique to pass a table to each child.
Lift each proposal before averaging and glue with `Decomposition.pass`.

Only a single fresh slot supplies the gain, so the loss is twice the
number of slots. It is independent of the tree, its depth, the graph,
the weighting and the cutoff. The scalar construction itself is a
separate premise of `local_law`.
-/

noncomputable section
namespace GNRS.Assembly.Core
open SimpleGraph Problem Metric

variable {V : Type*} {G : SimpleGraph V} {n k B : ℕ} {T : Decomposition G n}
  {l : V → V → ℝ} {h : V → ℝ} {D α η : ℝ}
  {Q : Fin (n+1) → Set V}

section
variable [PseudoMetricSpace V] {S : Setup V k} {P : Pieces T k}

/-- One node retains a compatible block of its incoming table and the
single random scalar drawn at that block's mean height. -/
structure State (S : Setup V k) (P : Pieces T k) (Q : Fin (n+1) → Set V)
    (α η : ℝ) (i : Fin (n+1)) where
  block : Block S (T.input i)
  Y : Draw V
  scalar : Scalar (P.piece i) Subtype.val (Q i) block.u S.D (delta k) α η Y

namespace State
variable {i : Fin (n+1)} (s : State S P Q α η i)

/-- The proposal determined by the selected block and its scalar. -/
def proposal : Proposal V := s.block.proposal s.Y

variable [Fintype V]

/-- Flatness holds on restored edges, even if the final graph does
not retain the edge. -/
lemma edge_flat (x y : T.bag i) (e : (P.piece i).Adj x y) :
    (s.block.fresh s.Y).cost x y ≤
      max |s.block.u x - s.block.u y| (2 * delta k * dist (x : V) (y : V)) := by
  rw [s.block.fresh_cost s.scalar.bound]
  exact s.scalar.flat x y e

/-- All pairs on the next adhesion are covered by the parent piece's
clique, or are the same vertex. This is the only place the clique
condition is needed for the comparison. -/
lemma adhesion_flat {b : Fin (n+1)} (hb : b ≠ 0)
    (p : State S P Q α η (T.parent b)) :
    (p.block.fresh p.Y).Flat (T.input b) p.block.u (delta k) := by
  intro x hx y hy
  by_cases same : x = y
  · subst y
    rw [Law.cost_self]
    exact le_max_of_le_left (abs_nonneg _)
  have px := ((Decomposition.input_iff hb).mp hx).2
  have py := ((Decomposition.input_iff hb).mp hy).2
  exact p.edge_flat ⟨x,px⟩ ⟨y,py⟩
    (P.clique b hb _ (Or.inr rfl) _ _ hx hy (fun eq => same (congrArg Subtype.val eq)))

/-- Constructing the proposals on all bags, with the full comparison
of a parent average against each outcome at the child. This recursion
depends only on proposed laws and their average traces. -/
theorem prepare (S : Setup V k) (P : Pieces T k)
    (sub : ∀ i, T.input i ⊆ Q i)
    (make : ∀ i, ∀ u : V → ℝ, (∀ x y, |u x - u y| ≤ 2 * dist x y) →
      ∃ Y, Scalar (P.piece i) Subtype.val (Q i) u S.D (delta k) α η Y) :
    ∃ d : ∀ i, State S P Q α η i,
      ∀ i, i ≠ 0 → ∀ a,
        (d (T.parent i)).proposal.average.Below ((d i).proposal.law a) (T.input i) := by
  have atBag (i : Fin (n+1)) (F : Fin (size k) → V → ℝ) (hist : S.History F) :
      ∃ q : State S P Q α η i, q.block.F = F := by
    obtain ⟨block,eq⟩ := Block.select (P.small i) hist
    obtain ⟨Y,scalar⟩ := make i block.u block.lip
    exact ⟨⟨block,Y,scalar⟩,eq⟩
  let link (i : Fin (n+1)) (q : State S P Q α η i) (p : State S P Q α η (T.parent i)) :=
    ∀ a, p.proposal.average.Below (q.proposal.law a) (T.input i)
  obtain ⟨root,_⟩ := atBag 0 0 .refl
  apply T.chooseAlong link root
  intro i hi p
  -- The comparison is used independently at the input of each child.
  obtain ⟨F,hist,dom⟩ := p.block.pass_table (P.small i) p.scalar.bound p.scalar.centered
    (adhesion_flat hi p)
  obtain ⟨q,eq⟩ := atBag i F hist
  refine ⟨q, q.block.accepts q.scalar.bound (fun a x hx => q.scalar.vanish a x (sub i hx)) ?_⟩
  rw [eq]
  exact dom

#print axioms edge_flat
#print axioms adhesion_flat
#print axioms prepare
end State
end

/-- The §7 local law on the entire graph from the per-piece scalar
construction. A finite common cutoff accommodates all possible heights
without normalizing `h`. The bound is simultaneous for all local pairs
in all pieces with their own anchor sets. -/
theorem local_law [Fintype V] (P : Pieces T k) (gc : G.Connected) (hl : Lengths G l)
    (hh : ∀ x y, |h x - h y| ≤ distance G l x y)
    (hD : 0 < D) (diam : ∀ x y, distance G l x y ≤ D)
    (sub : ∀ i, T.input i ⊆ Q i) (ne : ∀ i, (Q i).Nonempty)
    (small : ∀ i, (Q i).ncard ≤ B)
    (make : let _ := hl.metric gc
            ∀ i, ∀ u : V → ℝ, (∀ x y, |u x - u y| ≤ 2 * dist x y) →
              ∃ Y, Scalar (P.piece i) Subtype.val (Q i) u D (delta k) α η Y) :
    ∃ L : Law V, Fits (distance G l) h L ∧ T.LocalCore gc hl B α (factor k η) L := by
  let _ := hl.metric gc
  obtain ⟨o,_⟩ := ne 0
  obtain ⟨M,cap⟩ := (Set.finite_range (fun x => |h x| + 2 * D)).bddAbove
  let S : Setup V k := ⟨h,o,D,M,hD,diam,hh,fun x => cap ⟨x,rfl⟩⟩
  obtain ⟨d,link⟩ := State.prepare S P sub make
  have height (i : Fin (n+1)) (x : V) :
      (d i).proposal.average.oneMass x = M + h x :=
    (d i).block.average_height (d i).scalar.bound (d i).scalar.centered x
  have upper (x y : V) (e : G.Adj x y) :
      ∃ i, x ∈ T.bag i ∧ y ∈ T.bag i ∧ (d i).proposal.average.cost x y ≤ l x y := by
    -- Every final edge has a carrying piece, but upper bounds on all
    -- pairs of that piece are unnecessary for this step.
    obtain ⟨i,hx,hy,edge⟩ := P.carries e
    have flat := (d i).edge_flat ⟨x,hx⟩ ⟨y,hy⟩ edge
    exact ⟨i,hx,hy,((d i).block.upper (d i).Y x y flat).trans (hl.dist_le_edge gc e)⟩
  obtain ⟨L,hm,hu,keep⟩ := T.pass gc hl (fun i => (d i).proposal) link h
    (fun i x _ y _ => by rw [height, height, add_sub_add_left_eq_sub]) upper
  refine ⟨L,⟨hm,hu⟩,Q,sub,ne,small,?_⟩
  intro i x hx y hy pos short
  exact ((d i).block.fluctuation (d i).scalar ⟨x,hx⟩ ⟨y,hy⟩ pos short).trans
    ((keep i).2 x hx y hy)

#print axioms local_law
end GNRS.Assembly.Core
