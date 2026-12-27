import Proofs.Combinatorics.GNRSStripPorts

/-!
# The exterior graph used to reroute a crossing

Retain edges between the two boundaries of the collar. At a rim
vertex retain at most one edge, and only at a designated gate.
Every exterior connection entirely outside J is consequently
constant. Gates are the original active pins, with the identity
connection at the outer end.
-/

noncomputable section
namespace GNRS.Strip
open SimpleGraph Disc Set List

variable {V : Type*} {X : SimpleGraph V} {I J K C : Set V} {m : ℕ}
    {L : List V} {g n : Fin m → V} {x y : V}

/-- The relation for one oriented gate edge, independent of
whether it exists in the ambient graph. -/
def leads (K : Set V) (g n : Fin m → V) (x y : V) :=
  ∃ i, x = g i ∧ y = n i ∧ y ∈ K

def gateGraph (X : SimpleGraph V) (K : Set V) (g n : Fin m → V) : SimpleGraph V where
  Adj x y := X.Adj x y ∧ ((x ∈ K ∧ y ∈ K) ∨ leads K g n x y ∨ leads K g n y x)
  symm := ⟨by
    rintro x y ⟨e,h|h|h⟩
    · exact ⟨e.symm,.inl h.symm⟩
    · exact ⟨e.symm,.inr (.inr h)⟩
    exact ⟨e.symm,.inr (.inl h)⟩⟩
  loopless := ⟨fun _ e => e.1.ne rfl⟩

lemma gate_le (X : SimpleGraph V) (K : Set V) (g n : Fin m → V) : gateGraph X K g n ≤ X :=
  fun _ _ e => e.1

lemma gate_conn (s : C ⊆ K) (c : (X.induce C).Connected) :
    ((gateGraph X K g n).induce C).Connected :=
  c.mono (fun x y e => ⟨e,.inl ⟨s x.2,s y.2⟩⟩)

lemma gate_cut (out : x ∉ J) (e : (gateGraph X (J \ I) g n).Adj x y) :
    ∃ i, x = g i ∧ y = n i ∧ y ∈ J \ I := by
  rcases e.2 with h|h|⟨_,_,_,h⟩
  · exact (out h.1.1).elim
  · exact h
  exact (out h.1).elim

lemma gate_trivial (p : Via (gateGraph X (J \ I) g n) Jᶜ x y) : x = y := by
  obtain ⟨A,s,c,u,v⟩ := p
  apply propagate (P := fun z => x = z) c u rfl _ v
  intro a ha b hb e _
  obtain ⟨_,_,_,h⟩ := gate_cut (s ha) e
  exact (s hb h.1).elim

lemma gate_away (inner : I ⊆ J) (out : ∀ i, g i ∉ J)
    (e : (gateGraph X (J \ I) g n).Adj x y) : x ∉ I := by
  rcases e.2 with h|⟨i,rfl,_⟩|⟨_,_,_,h⟩
  · exact h.1.2
  · exact fun m => out i (inner m)
  exact h.2

namespace Ports

variable (t : Ports L g)

include t in
lemma outside (off : Disjoint (nodes L) J) (i : Fin m) : g i ∉ J := by
  rw [← t.matchPin i]
  exact Set.disjoint_left.mp off (List.get_mem _ _)

def gates (X : SimpleGraph V) (I : Set V) (n : Fin m → V)
    (nd : L.Nodup) (off : Disjoint (nodes L) J) :
    Route.Gates (gateGraph X (J \ I) g n) L.get J g where
  distinct := t.inj nd
  port := t.pos
  one := t.mono.injective
  order := t.order
  outside _ := Set.disjoint_left.mp off (List.get_mem _ _)
  border := t.outside off
  next := n
  cut _ _ x _ e := by
    obtain ⟨i,u,v,_⟩ := gate_cut x e
    exact ⟨i,u,v⟩
  apart _ _ p := t.inj nd (gate_trivial p)
  outer i _ p := nd.injective_get ((t.matchPin i).trans (gate_trivial p))

end Ports

#print axioms leads
#print axioms gateGraph
#print axioms gate_le
#print axioms gate_conn
#print axioms gate_cut
#print axioms gate_trivial
#print axioms gate_away
#print axioms Ports.outside
#print axioms Ports.gates
end GNRS.Strip
