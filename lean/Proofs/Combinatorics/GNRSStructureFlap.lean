import Proofs.Combinatorics.GNRSStructureJoin

/-!
# Components outside a central bag

A flap is a component of a region after the central bag has been
removed. Use ambient vertex sets throughout. Its rim consists of
the vertices of the bag adjacent to that component. In a connected
region with a nonempty central bag every rim is nonempty, and the
flap together with its rim is connected in the original graph.
These facts ensure that subsequent clique completions do not enter
the graph on which the recursion tests for excluded minors.
-/

noncomputable section
namespace GNRS.Structure
open SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {W B C D : Set V} {x y : V}

/-- Propagate a vertex property inside an induced connected subgraph. -/
lemma propagate (hc : (G.induce W).Connected) (P : V → Prop)
    (step : ∀ x ∈ W, P x → ∀ y ∈ W, G.Adj x y → P y)
    (hx : x ∈ W) (hy : y ∈ W) (init : P x) : P y := by
  have go {u v : W} (q : (G.induce W).Walk u v) : P u → P v := by
    induction q with
    | nil => exact id
    | @cons u w v e q ih => exact fun h => ih (step u u.property h w w.property e)
  exact go (hc.preconnected ⟨x,hx⟩ ⟨y,hy⟩).some init

/-- Maximal connected set in the complement, relative to the region. -/
structure Flap (G : SimpleGraph V) (W B C : Set V) : Prop where
  sub : C ⊆ W \ B
  conn : (G.induce C).Connected
  closed : ∀ x ∈ C, ∀ y ∈ W \ B, G.Adj x y → y ∈ C

/-- The adhesion for recursing on a flap. -/
def rim (G : SimpleGraph V) (B C : Set V) : Set V :=
  {x ∈ B | ∃ y ∈ C, G.Adj x y}

lemma rim_sub : rim G B C ⊆ B := fun _ h => h.1

namespace Flap

/-- Lift the Mathlib connected component containing the point back
to a set of ambient vertices. -/
theorem exists_mem (G : SimpleGraph V) (hx : x ∈ W \ B) :
    ∃ C, Flap G W B C ∧ x ∈ C := by
  let z : ↥(W \ B) := ⟨x,hx⟩
  let K := (G.induce (W \ B)).connectedComponentMk z
  let C := Subtype.val '' K.supp
  let f : K.toSimpleGraph →g G.induce C :=
    ⟨fun u => ⟨u.val.val,u.val,u.property,rfl⟩, fun {_ _} h => h⟩
  refine ⟨C,⟨?_,?_,?_⟩,z,rfl,rfl⟩
  · rintro _ ⟨u,_,rfl⟩
    exact u.property
  · refine (connected_iff_exists_forall_reachable _).mpr ⟨f ⟨z,rfl⟩,?_⟩
    rintro ⟨_,u,hu,rfl⟩
    exact (K.connected_toSimpleGraph.preconnected ⟨z,rfl⟩ ⟨u,hu⟩).map f
  · rintro _ ⟨u,hu,rfl⟩ y hy e
    exact ⟨⟨y,hy⟩,(K.mem_supp_congr_adj
      (show (G.induce (W \ B)).Adj u ⟨y,hy⟩ from e)).mp hu,rfl⟩

theorem nonempty (h : Flap G W B C) : C.Nonempty := by
  obtain ⟨x⟩ := h.conn.nonempty
  exact ⟨x,x.property⟩

theorem subset (h : Flap G W B C) (e : Flap G W B D) (hx : x ∈ C) (hd : x ∈ D) :
    C ⊆ D :=
  fun _ hy => propagate h.conn (· ∈ D) (fun u _ hu v hv => e.closed u hu v (h.sub hv)) hx hy hd

theorem disjoint (h : Flap G W B C) (e : Flap G W B D) (hne : C ≠ D) :
    Disjoint C D := Set.disjoint_left.mpr fun _ hc hd =>
  hne (Set.Subset.antisymm (h.subset e hc hd) (e.subset h hd hc))

/-- Inside the region an edge out of a flap can go only to its rim. -/
lemma exit (h : Flap G W B C) (hx : x ∈ C) (hy : y ∈ W) (e : G.Adj x y) :
    y ∈ C ∪ rim G B C := by
  by_cases b : y ∈ B
  · exact Or.inr ⟨b,x,hx,e.symm⟩
  exact Or.inl (h.closed x hx y ⟨hy,b⟩ e)

/-- Nonempty adhesions follow from connectedness, without adding
vertices to the rim. -/
theorem meets (h : Flap G W B C) (conn : (G.induce W).Connected)
    (sub : B ⊆ W) (hb : B.Nonempty) : (rim G B C).Nonempty := by
  obtain ⟨x,hx⟩ := h.nonempty
  obtain ⟨b,bb⟩ := hb
  by_contra empty
  have step (u : V) (_ : u ∈ W) (hu : u ∈ C) (v : V) (hv : v ∈ W) (e : G.Adj u v) :
      v ∈ C :=
    (h.exit hu hv e).resolve_right (fun r => empty ⟨v,r⟩)
  exact (h.sub (propagate conn (· ∈ C) step (h.sub hx).1 (sub bb) hx)).2 bb

/-- Every rim vertex has a neighbor inside the flap. -/
theorem child (h : Flap G W B C) : (G.induce (C ∪ rim G B C)).Connected := by
  obtain ⟨x,hx⟩ := h.nonempty
  let f : G.induce C →g G.induce (C ∪ rim G B C) :=
    ⟨fun v => ⟨v,Or.inl v.property⟩, fun {_ _} e => e⟩
  refine (connected_iff_exists_forall_reachable _).mpr ⟨f ⟨x,hx⟩,?_⟩
  rintro ⟨v,hv⟩
  rcases hv with c | ⟨_,y,hy,e⟩
  · exact (h.conn.preconnected ⟨x,hx⟩ ⟨v,c⟩).map f
  exact ((h.conn.preconnected ⟨x,hx⟩ ⟨y,hy⟩).map f).trans (Adj.reachable e.symm)

end Flap

#print axioms propagate
#print axioms Flap
#print axioms rim
#print axioms rim_sub
#print axioms Flap.exists_mem
#print axioms Flap.nonempty
#print axioms Flap.subset
#print axioms Flap.disjoint
#print axioms Flap.exit
#print axioms Flap.meets
#print axioms Flap.child

end GNRS.Structure
