import Proofs.Combinatorics.GNRSStripAllocation

/-!
# Access from one restored vertex to both gate rims

The full graph supplies the edges incident to the restored vertex.
All other edges used are edges of the common host. With the two
gate cells already allocated, each half of a restoration witness
stays on its assigned side until it reaches the restored vertex.
-/

noncomputable section
namespace GNRS.Strip
open SimpleGraph Disc Set

variable {V : Type*} {G H E : SimpleGraph V} {A B K J S T X Y Z D L R : Set V}
    {x y z : V} {P : List V}


/-- Restrict the available apex edges to a specified attachment set. -/
def starAt (G : SimpleGraph V) (z : V) (X : Set V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ (x = z ∧ y ∈ X ∨ y = z ∧ x ∈ X)
  symm := ⟨fun _ _ e => ⟨e.1.symm,e.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

/-- Only the edge at z needs to be known in G instead of E. -/
def restore (E G : SimpleGraph V) (z : V) := E ⊔ starAt G z Set.univ

lemma restore_sub (le : E ≤ G) : restore E G z ≤ G :=
  sup_le le (fun _ _ h => h.1)

lemma restore_step (e : (restore E G z).Adj x y) (a : x ≠ z) (b : y ≠ z) : E.Adj x y :=
  e.resolve_right fun s => s.2.elim (fun m => a m.1) (fun n => b n.1)

/-- A neighbor in the gate society, with its route to the gate
rim in the assigned side. -/
def Entry (E G : SimpleGraph V) (z : V) (A X L : Set V) :=
  ∃ y ∈ A ∩ X, G.Adj z y ∧ ∃ u ∈ L, Via E A y u

/-- A common connected witness for both sides. Its ends can be
connected to the gate rims without using the new deletions. -/
structure Witness (E G : SimpleGraph V) (z : V) (Z X Y L R D : Set V) : Prop where
  apex : z ∈ Z
  used : z ∈ D
  live : D ⊆ insert z Zᶜ
  inside : D ⊆ X ∩ Y
  conn : ((restore E G z).induce D).Connected
  first : ∃ x ∈ D, ∃ u ∈ L, Via E Zᶜ x u
  second : ∃ x ∈ D, ∃ u ∈ R, Via E Zᶜ x u

namespace Witness
variable (w : Witness E G z Z X Y L R D)
include w

lemma symm : Witness E G z Z Y X R L D :=
  ⟨w.apex,w.used,w.live,fun _ m => (w.inside m).symm,w.conn,w.second,w.first⟩

/-- Propagation from the gate-facing end cannot first leave the
side at an ordinary edge. Hence it arrives at z from this side. -/
theorem entry (le : E ≤ G) (a : Allocation E Z K J A B) (sub : L ⊆ K) :
    Entry E G z A X L := by
  obtain ⟨x,m,u,h,p⟩ := w.first
  have q := a.path (a.first (sub h)) p.symm
  have out : z ∉ A := fun t => a.alive t w.apex
  by_contra no
  suffices bad : Via E A z u from out bad.start
  apply propagate (P := fun x => Via E A x u) w.conn m q.symm _ w.used
  intro t ht y hy e prev
  have ne : t ≠ z := fun f => out (f ▸ prev.start)
  by_cases eq : y = z
  · subst y
    exact (no ⟨t,⟨prev.start,(w.inside ht).1⟩,restore_sub le e.symm,u,h,prev⟩).elim
  have edge := restore_step e ne eq
  have place := a.step prev.start ((w.live hy).resolve_left eq) edge
  exact (prev.symm.step place edge).symm

theorem both (le : E ≤ G) (a : Allocation E Z K J A B) (sub : L ⊆ K) (other : R ⊆ J) :
    Entry E G z A X L ∧ Entry E G z B Y R :=
  ⟨w.entry le a sub,w.symm.entry le a.symm other⟩

#print axioms symm
#print axioms entry
#print axioms both
end Witness

#print axioms starAt
#print axioms restore
#print axioms restore_sub
#print axioms restore_step
#print axioms Entry
#print axioms Witness
end GNRS.Strip
