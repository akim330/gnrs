import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Lemmas

/-!
# Connections in one vertex universe for the two paths theorem

All graphs in the recursive cuts live on the original vertex type.
A connection in a set can be witnessed by any connected subset containing
its ends. This convention lets two paths meet at a terminal without any
choice of a parametrization. The underlying connectivity throughout is
Mathlib's connectivity of the induced graph.
-/

noncomputable section
namespace GNRS.Disc
open SimpleGraph Set

variable {V : Type*} {G : SimpleGraph V} {S T A B : Set V} {x y z : V}

lemma point (G : SimpleGraph V) (x : V) : (G.induce {x}).Connected := by
  refine (connected_iff_exists_forall_reachable _).mpr ⟨⟨x, rfl⟩, ?_⟩
  rintro ⟨y, hy⟩
  change y = x at hy
  subst y
  exact .rfl

lemma inhabited (c : (G.induce A).Connected) : A.Nonempty := by
  obtain ⟨x⟩ := c.nonempty
  exact ⟨x, x.property⟩

/-- Two sets joined by an edge, with no disjointness requirement. -/
def Touch (G : SimpleGraph V) (A B : Set V) : Prop :=
  ∃ x ∈ A, ∃ y ∈ B, G.Adj x y

lemma Touch.symm (t : Touch G A B) : Touch G B A := by
  obtain ⟨x, hx, y, hy, e⟩ := t
  exact ⟨y, hy, x, hx, e.symm⟩

lemma Touch.mono (t : Touch G A B) (a : A ⊆ S) (b : B ⊆ T) : Touch G S T := by
  obtain ⟨x, hx, y, hy, e⟩ := t
  exact ⟨x, a hx, y, b hy, e⟩

lemma Touch.join (t : Touch G A B) (ca : (G.induce A).Connected)
    (cb : (G.induce B).Connected) : (G.induce (A ∪ B)).Connected := by
  obtain ⟨_, hx, _, hy, e⟩ := t
  exact connected_induce_union ca.preconnected cb.preconnected hx hy e

lemma insert_connected (c : (G.induce A).Connected) (hy : y ∈ A) (e : G.Adj x y) :
    (G.induce (insert x A)).Connected := by
  rw [← singleton_union]
  exact connected_induce_union (point G x).preconnected c.preconnected rfl hy e

/-- Propagate a property within a connected set. -/
lemma propagate (c : (G.induce S).Connected) {P : V → Prop}
    (hx : x ∈ S) (init : P x)
    (step : ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → P u → P v) (hy : y ∈ S) : P y := by
  have aux (v : S) (r : (G.induce S).Reachable ⟨x, hx⟩ v) : P v.val := by
    rw [reachable_iff_reflTransGen] at r
    induction r with
    | refl => exact init
    | @tail u v _ e ih => exact step _ u.property _ v.property e ih
  exact aux ⟨y, hy⟩ (c _ _)

/-- Witness a path between two vertices in a prescribed set. -/
def Via (G : SimpleGraph V) (S : Set V) (x y : V) : Prop :=
  ∃ A ⊆ S, (G.induce A).Connected ∧ x ∈ A ∧ y ∈ A

namespace Via

lemma start (p : Via G S x y) : x ∈ S := by
  obtain ⟨_, s, _, hx, _⟩ := p
  exact s hx

lemma finish (p : Via G S x y) : y ∈ S := by
  obtain ⟨_, s, _, _, hy⟩ := p
  exact s hy

lemma refl (G : SimpleGraph V) (hx : x ∈ S) : Via G S x x :=
  ⟨{x}, singleton_subset_iff.mpr hx, point G x, rfl, rfl⟩

lemma mono (p : Via G S x y) (s : S ⊆ T) : Via G T x y := by
  obtain ⟨A, a, c, hx, hy⟩ := p
  exact ⟨A, a.trans s, c, hx, hy⟩

lemma symm (p : Via G S x y) : Via G S y x := by
  obtain ⟨A, a, c, hx, hy⟩ := p
  exact ⟨A, a, c, hy, hx⟩

lemma trans (p : Via G S x y) (q : Via G S y z) : Via G S x z := by
  obtain ⟨A, a, c, hx, hy⟩ := p
  obtain ⟨B, b, d, hy', hz⟩ := q
  exact ⟨A ∪ B, union_subset a b, induce_union_connected c.preconnected
    d.preconnected ⟨y, hy, hy'⟩, .inl hx, .inr hz⟩

lemma step (p : Via G S x y) (hz : z ∈ S) (e : G.Adj y z) : Via G S x z := by
  obtain ⟨A, a, c, hx, hy⟩ := p
  exact ⟨insert z A, insert_subset hz a, insert_connected c hy e.symm, .inr hx, .inl rfl⟩

lemma along (c : (G.induce A).Connected) (sub : A ⊆ S)
    (hx : x ∈ A) (hy : y ∈ A) : Via G S x y := ⟨A, sub, c, hx, hy⟩

lemma gather (hx : x ∈ S) (all : ∀ y ∈ S, Via G S x y) : (G.induce S).Connected := by
  apply G.induce_connected_of_patches x hx
  intro y hy
  obtain ⟨A, a, c, h, k⟩ := all y hy
  exact ⟨A, a, h, k, c _ _⟩

end Via

/-- The component containing x in the graph restricted to S. -/
def part (G : SimpleGraph V) (S : Set V) (x : V) : Set V :=
  {y | Via G S x y}

lemma mem_part (G : SimpleGraph V) (hx : x ∈ S) : x ∈ part G S x := Via.refl G hx

lemma part_sub (G : SimpleGraph V) (S : Set V) (x : V) : part G S x ⊆ S :=
  fun _ h => Via.finish h

lemma part_closed (hy : y ∈ part G S x) (hz : z ∈ S) (e : G.Adj y z) : z ∈ part G S x :=
  Via.step hy hz e

lemma part_connected (G : SimpleGraph V) (hx : x ∈ S) :
    (G.induce (part G S x)).Connected := by
  apply Via.gather (mem_part G hx)
  rintro y ⟨A, a, c, h, k⟩
  exact Via.along c (fun _ hv => Via.along c a h hv) h k

/-- Neighbors of A restricted to a specified set S. -/
def ports (G : SimpleGraph V) (S A : Set V) : Set V :=
  {x ∈ S | ∃ y ∈ A, G.Adj x y}

/-- A separation from the boundary requires at least four vertices.
We also quantify over disconnected candidate interiors. -/
def Robust (G : SimpleGraph V) (S R : Set V) : Prop :=
  ∀ A ⊆ S \ R, A.Nonempty → 3 < (ports G (S \ A) A).ncard

#print axioms point
#print axioms inhabited
#print axioms Touch.symm
#print axioms Touch.mono
#print axioms Touch.join
#print axioms insert_connected
#print axioms propagate
#print axioms Via.start
#print axioms Via.finish
#print axioms Via.refl
#print axioms Via.mono
#print axioms Via.symm
#print axioms Via.trans
#print axioms Via.step
#print axioms Via.along
#print axioms Via.gather
#print axioms mem_part
#print axioms part_sub
#print axioms part_closed
#print axioms part_connected
end GNRS.Disc
