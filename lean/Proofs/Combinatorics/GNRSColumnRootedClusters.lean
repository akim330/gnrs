import Proofs.Combinatorics.GNRSColumnContractible
import Proofs.Combinatorics.GNRSColumnGeometryCone
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

/-!
# Contracting towards prescribed terminals

A block contains the terminal used to name it. Merge the block of a
nonterminal with an adjacent block, leaving the latter name in use.
Deleting that name in the smaller graph erases both old names, which
is why we choose the edge by `contractible_at`. All other deletions
preserve connectivity by projecting paths. This yields a two-connected
minor on exactly the designated terminals, stored as actual branch
sets of the original graph.
-/

noncomputable section
open scoped Classical
namespace GNRS.Column
open SimpleGraph Set

variable {V : Type*} {G H : SimpleGraph V} {S U T : Set V} {x y : V}

/-- Adjacency between distinct names is witnessed by an actual host edge. -/
def touchesGraph (G : SimpleGraph V) (B : V → Set V) : SimpleGraph V where
  Adj i j := i ≠ j ∧ Touches G (B i) (B j)
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Connected, disjoint pieces named by surviving vertices of S. -/
structure Clusters (G : SimpleGraph V) (S T : Set V) (B : V → Set V) : Prop where
  contains : ∀ i ∈ T, i ∈ B i
  loc : ∀ i ∈ T, B i ⊆ S
  conn : ∀ i ∈ T, (G.induce (B i)).Connected
  apart : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Disjoint (B i) (B j)
  two : Robust (touchesGraph G B) T 2

lemma induce_one (G : SimpleGraph V) (v : V) : (G.induce {v}).Connected := by
  refine (connected_iff_exists_forall_reachable _).mpr ⟨⟨v, rfl⟩, ?_⟩
  rintro ⟨w, hw⟩
  change w = v at hw
  subst w
  exact .rfl

/-- A retraction which maps an edge to an edge or a single point
preserves preconnectedness. Pull back a cut to the source graph. -/
lemma preconnected_retract (c : (G.induce S).Preconnected)
    (sub : T ⊆ S) (f : V → V) (maps : MapsTo f S T) (fix : EqOn f id T)
    (edges : ∀ i j, G.Adj i j → f i ≠ f j → H.Adj (f i) (f j)) :
    (H.induce T).Preconnected := by
  by_contra bad
  obtain ⟨A,ha⟩ := cut_exists bad
  obtain ⟨a,h⟩ := ha.inside
  obtain ⟨b,hb,nb⟩ := ha.outside
  have fa : f a = a := fix (ha.sub h)
  have fb : f b = b := fix hb
  apply CutSide.disconnected (A := S ∩ f ⁻¹' A) _ c
  refine ⟨inter_subset_left, ⟨a,sub (ha.sub h), show f a ∈ A by rwa [fa]⟩,
    ⟨b,sub hb,fun k => nb (fb ▸ (show f b ∈ A from k.2))⟩, ?_⟩
  intro i j hi hj ij
  have hh : f i ∈ A := hi.2
  refine ⟨hj, show f j ∈ A from ?_⟩
  by_cases eq : f i = f j
  · rwa [← eq]
  exact ha.closed hh (maps hj) (edges i j ij eq)

namespace Clusters

/-- Contract x onto y. The value at x will no longer be inspected. -/
def merge (B : V → Set V) (x y i : V) := if i = y then B y ∪ B x else B i

/-- The corresponding map of the old vertex labels. -/
def collapse (x y i : V) := if i = x then y else i

lemma lift_block (B : V → Set V) (x y i : V) :
    B i ⊆ merge B x y (collapse x y i) := by
  by_cases e : i = x
  · subst i
    simp [merge,collapse]
  by_cases f : i = y
  · subst i
    simp [merge,collapse,e]
  simp [merge,collapse,e,f]

lemma lift_adj (B : V → Set V) (x y i j : V) (h : (touchesGraph G B).Adj i j)
    (ne : collapse x y i ≠ collapse x y j) :
    (touchesGraph G (merge B x y)).Adj (collapse x y i) (collapse x y j) := by
  obtain ⟨a,ha,b,hb,ab⟩ := h.2
  exact ⟨ne,a,lift_block B x y i ha,b,lift_block B x y j hb,ab⟩

variable {B : V → Set V} [Fintype V]

/-- For any permitted deletion, lift the deleted name to its full
preimage. This removes two vertices only if the merged name was hit. -/
lemma robust_merge (h : Clusters G S T B) (hy : y ∈ T)
    (adj : (touchesGraph G B).Adj x y)
    (rem : ((touchesGraph G B).induce (T \ {x,y})).Preconnected) :
    Robust (touchesGraph G (merge B x y)) (T \ {x}) 2 := by
  intro D size
  let P := {i ∈ T | collapse x y i ∉ D}
  have conn : ((touchesGraph G B).induce P).Preconnected := by
    by_cases del : y ∈ D
    · have small : D.Subsingleton := ncard_le_one_iff_subsingleton.mp (by omega)
      have eq : D = {y} := Subset.antisymm (fun _ a => small a del) (singleton_subset_iff.mpr del)
      have p : P = T \ {x,y} := by
        ext i
        simp [P,eq,collapse]
        tauto
      rw [p]
      exact rem
    · have p : P = T \ (D \ {x}) := by
        ext i
        by_cases hi : i = x <;> simp [P,collapse,hi,del]
      rw [p]
      exact h.two _ (lt_of_le_of_lt (ncard_le_ncard sdiff_subset) size)
  have ne : x ≠ y := adj.1
  refine preconnected_retract conn ?_ (collapse x y) ?_ ?_ (lift_adj B x y)
  · intro i hi
    have hn : i ≠ x := hi.1.2
    exact ⟨hi.1.1, by simpa [collapse,hn] using hi.2⟩
  · intro i hi
    refine ⟨?_,hi.2⟩
    unfold collapse
    split
    · exact ⟨hy,ne.symm⟩
    · exact ⟨hi.1,by assumption⟩
  · exact fun i hi => ite_eq_right (show i ≠ x from hi.1.2)

/-- Merge two pieces along a contact edge, retaining the second name. -/
lemma step (h : Clusters G S T B) (hx : x ∈ T) (hy : y ∈ T)
    (adj : (touchesGraph G B).Adj x y)
    (rem : ((touchesGraph G B).induce (T \ {x,y})).Preconnected) :
    Clusters G S (T \ {x}) (merge B x y) where
  contains i hi := by
    by_cases e : i = y
    · subst i
      exact (show B y ⊆ merge B x y y by simp [merge]) (h.contains y hy)
    · simpa [merge,e] using h.contains i hi.1
  loc i hi := by
    unfold merge
    split
    · exact union_subset (h.loc y hy) (h.loc x hx)
    · exact h.loc i hi.1
  conn i hi := by
    unfold merge
    by_cases eq : i = y
    · rw [ite_eq_left eq]
      obtain ⟨a,ha,b,hb,e⟩ := adj.2
      exact connected_induce_union (h.conn y hy).preconnected
        (h.conn x hx).preconnected hb ha e.symm
    · rw [ite_eq_right eq]
      exact h.conn i hi.1
  apart i hi j hj ne := by
    have ni : i ≠ x := hi.2
    have nj : j ≠ x := hj.2
    unfold merge
    split_ifs with ei ej
    · exact (ne (ei.trans ej.symm)).elim
    · exact Set.disjoint_union_left.mpr
        ⟨h.apart y hy j hj.1 (Ne.symm ej), h.apart x hx j hj.1 nj.symm⟩
    · exact Set.disjoint_union_right.mpr
        ⟨h.apart i hi.1 y hy ei, h.apart i hi.1 x hx ni⟩
    · exact h.apart i hi.1 j hj.1 ne
  two := h.robust_merge hy adj rem

omit [Fintype V] in
/-- Start with singleton pieces. -/
lemma singletons (two : Robust G S 2) : Clusters G S S (fun v => {v}) where
  contains _ _ := rfl
  loc _ hi := singleton_subset_iff.mpr hi
  conn i _ := induce_one G i
  apart _ _ _ _ ne := by simpa using ne
  two := by
    have eq : touchesGraph G (fun v => {v}) = G := by
      ext i j
      change (i ≠ j ∧ Touches G {i} {j}) ↔ _
      simp only [Touches, mem_singleton_iff, exists_eq_left]
      exact ⟨And.right,fun h => ⟨h.ne,h⟩⟩
    rwa [eq]

/-- Keep exactly the requested names. A minimal surviving label set
cannot contain an extra vertex, since it could be contracted away. -/
theorem rooted (two : Robust G S 2) (sub : U ⊆ S) (size : 2 ≤ U.ncard) :
    ∃ B, Clusters G S U B := by
  let family : Set (Set V) := {T | U ⊆ T ∧ ∃ B, Clusters G S T B}
  obtain ⟨T,⟨ut,B,h⟩,least⟩ := Set.exists_min_image family ncard
    (toFinite _) ⟨S,sub,_,singletons two⟩
  have tu : T ⊆ U := by
    intro x hx
    by_contra nx
    obtain ⟨y,hy,e,c⟩ := contractible_at h.two (size.trans (ncard_le_ncard ut)) hx
    have small : T \ {x} ∈ family := by
      refine ⟨fun i hi => ⟨ut hi,?_⟩,_,h.step hx hy e c⟩
      exact fun he => nx ((show i = x from he) ▸ hi)
    have lt : T \ {x} ⊂ T := ⟨sdiff_subset, fun he => (he hx).2 rfl⟩
    exact (ncard_lt_ncard lt).not_ge (least _ small)
  exact ⟨B, by rwa [Subset.antisymm ut tu]⟩

#print axioms induce_one
#print axioms preconnected_retract
#print axioms lift_block
#print axioms lift_adj
#print axioms robust_merge
#print axioms step
#print axioms singletons
#print axioms rooted

end Clusters
end GNRS.Column
