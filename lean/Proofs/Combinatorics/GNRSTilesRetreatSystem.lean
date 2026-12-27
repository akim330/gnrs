import Proofs.Combinatorics.GNRSTilesRetreatSites

/-!
# Returning all the selected rings to the societies

The ring graph contributes exactly its old edges to the new
society. No pieces outside the covered region can attach to it,
by the support invariant of the actual compressed graph.
-/

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph Disc Column Depth Depth.Surface Round Flat Steiner

universe u
variable {V : Type u} {G P E : SimpleGraph V} {L M N : List V}
  {S T Z K R C : Set V} {n d i j t : ℕ} {U : Channel P n d}
open Function
variable {q m : ℕ} {k l : Fin q} {f : Fin q → List V}
  {cell : Fin q → Set V} {net : Fin q → SimpleGraph V}
  {A : Surface S (Set.range f) m}
variable {g : Fin q → List V} {B : Surface T (Set.range g) m}
  {I : Set (Fin q)} {Y : Fin q → Set V} {H : Fin q → SimpleGraph V}

/-- Rename the ambient parameters without transporting the channel
itself. Its vertex sets, paths and order remain definitionally equal. -/
def Active.rename (a : Active E C Z M n d) (graph : E = P) (dom : C = K)
    (order : M = L) : Active P K Z L n d where
  P := a.P
  K := a.K
  L := a.L
  U := a.U
  ring := by rw [← order]; exact a.ring
  robust := a.robust
  crossing := by rw [← order]; exact a.crossing
  sub := by rw [← dom]; exact a.sub
  real := by rw [← graph,← dom]; exact a.real
  casing := by rw [← graph,← dom]; exact a.casing

#print axioms Active.rename

namespace Retreat
variable (r : Retreat A B I Y H)

theorem old_edge {x y : V} (hx : x ∈ cell k) (hy : y ∈ cell k)
    (e : (net k).Adj x y) : (graphs I H cell net k).Adj x y := by
  unfold graphs
  split
  · exact .inl ⟨e,hx,hy⟩
  exact e

theorem added_edge {x y : V} (h : k ∈ I) (e : (H k).Adj x y) :
    (graphs I H cell net k).Adj x y := by
  rw [graphs,ite_eq_left h]
  exact .inr e

include r

theorem system (sys : Surface.System G Z B cell net)
    (sup : Supported G (unionCells T cell ∪ Z)) :
    Surface.System G Z A (cells I Y cell) (graphs I H cell net) := by
  refine ⟨r.disjoint sys,r.footprint sys,r.orders,?_,?_⟩
  · rw [r.region]
    intro x hx y hy e
    rcases sys.edges x hx y hy e with u|⟨k,p,q,w⟩
    · rcases r.edges x y u with m|⟨k,h,m⟩
      · exact .inl m
      have edge := r.ring k h
      exact .inr ⟨k,added h (edge.ends m),added h (edge.ends m.symm),added_edge h m⟩
    exact .inr ⟨k,old k p,old k q,old_edge p q w⟩
  rw [r.region]
  intro C c
  have empty : Structure.rim G (unionCells T cell) C \ Z = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro x ⟨⟨_,y,t,e⟩,_⟩
    exact (c.sub t).2 (sup e.symm)
  dsimp only
  rw [empty]
  exact ⟨Set.empty_subset _,by simp,fun _ m => m.elim⟩

theorem faithful (ok : Faithful G Z cell net) (clean : ∀ k ∈ I, Disjoint (Y k) Z)
    (real : ∀ k ∈ I, H k ≤ G) :
    Faithful G Z (cells I Y cell) (graphs I H cell net) := by
  intro k
  by_cases h : k ∈ I
  · rw [cells,graphs,ite_eq_left h,ite_eq_left h]
    exact (r.ring k h).narrow (clean k h) (real k h) (ok.narrow k)
  rw [cells,graphs,ite_eq_right h,ite_eq_right h]
  exact ok k

/-- A protected ring for every newly active index. -/
def active (r : Retreat A B I Y H) (sys : Surface.System G Z B cell net)
    (h : k ∈ I) (clean : Disjoint (Y k) Z) (conn : Biconnected (H k) (Y k))
    {W : Channel (H k) n d} (w : Crossing W (Y k) (nodes (g k)) (nodes (f k))) :
    Active (graphs I H cell net k) (cells I Y cell k) Z (f k) n d :=
  (Active.install (net k) (r.ring k h) conn w (r.common sys h) clean).rename
    (by rw [graphs,ite_eq_left h]) (by rw [cells,ite_eq_left h]) rfl

/-- Every previously protected passive index retains its channel. -/
def passive (r : Retreat A B I Y H) (h : k ∉ I)
    (a : Active (net k) (cell k) Z (g k) n d) :
    Active (graphs I H cell net k) (cells I Y cell k) Z (f k) n d :=
  a.rename (by rw [graphs,ite_eq_right h]) (by rw [cells,ite_eq_right h]) (r.same k h)

#print axioms old_edge
#print axioms added_edge
#print axioms system
#print axioms faithful
#print axioms active
#print axioms passive

end Retreat
end GNRS.Tiles
