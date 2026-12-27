import Proofs.Combinatorics.GNRSStripRoot
import Proofs.Combinatorics.GNRSCylinderNest

/-!
# Trapping a local rim arc between two spare paths

A connected set joining the spare pins along an inner row blocks
any path from the local rim arc to a remote rim contact. On the
near side of the inner row, work in the planar graph. The spare
paths themselves are absent from the local graph. Consequently
every first contact with the row is between the spare paths.
-/

noncomputable section
namespace GNRS.Strip
open SimpleGraph Disc Set List

variable {V : Type*} {X P : SimpleGraph V} {D K T C O I : Set V}
    {A B : List V} {u v x y : V}

/-- A connected fence between u and v, with an ordered list A of
sources on one side and a set O of exterior targets on the other. -/
structure Fence (P : SimpleGraph V) (C O : Set V) (A : List V) (u v : V) : Prop where
  conn : (P.induce C).Connected
  left : u ∈ C
  right : v ∈ C
  clear : Clear P Set.univ (A ++ [v])
  block : ∀ y ∈ O, Clear P Set.univ (u :: (A ++ [v,y]))

namespace Fence
variable (f : Fence P C O A u v)
include f

lemma between (hx : x ∈ A) (hy : y ∈ O) (via : Via P Cᶜ x y) : False := by
  obtain ⟨L,s,c,m,n⟩ := via
  have order : [u,x,v,y] <+ u :: (A ++ [v,y]) :=
    ((List.singleton_sublist.mpr hx).append (List.Sublist.refl [v,y])).cons_cons u
  exact f.block y hy order ⟨C,L,subset_univ _,subset_univ _,f.conn,c,
    Set.disjoint_right.mpr fun _ h => s h,f.left,f.right,m,n⟩

end Fence

/-- K is the open part of a planar collar up to the full row T.
D is the local analysis domain. Any part of the fence in this
domain lies on T. -/
structure BendSide (X P : SimpleGraph V) (D K T C O : Set V)
    (A : List V) (u v : V) : Prop extends Fence P C O A u v where
  start : nodes A ⊆ D ∩ K
  free : Disjoint (D ∩ K) C
  step : ∀ ⦃x y⦄, x ∈ D ∩ K → X.Adj x y → P.Adj x y ∧ y ∈ D ∧ (y ∈ K ∨ y ∈ T)

namespace BendSide

/-- Only the components from the chosen arc may be used. -/
def region (P : SimpleGraph V) (D K : Set V) (A : List V) :=
  bank P (D ∩ K) (nodes A)

lemma inside : region P D K A ⊆ D ∩ K := bank_sub _ _ _

variable (s : BendSide X P D K T C O A u v)
include s

lemma source : nodes A ⊆ region P D K A := fun x h => ⟨x,h,Via.refl _ (s.start h)⟩

lemma closed (h : x ∈ region P D K A) (e : X.Adj x y) :
    P.Adj x y ∧ (y ∈ region P D K A ∨ y ∈ D ∩ T) := by
  obtain ⟨a,m,b|b⟩ := s.step (inside h) e
  · exact ⟨a,.inl (bank_closed h ⟨m,b⟩ a)⟩
  exact ⟨a,.inr ⟨m,b⟩⟩

lemma no_return (h : x ∈ region P D K A) (out : y ∈ O) (p : Via P Cᶜ x y) : False := by
  obtain ⟨a,m,q⟩ := h
  exact s.between m out ((q.symm.mono (fun _ r => Set.disjoint_left.mp s.free r)).trans p)

/-- Every first contact with the full row actually lies in L
provided the rest can reach an exterior target off the fence. -/
theorem barrier {L : Set V} (away : Disjoint K I)
    (hit : D ∩ T ∩ C ⊆ L) (exit : ∀ y ∈ T, y ∉ C → ∃ z ∈ O, Via P Cᶜ y z) :
    Barrier X I A L := by
  refine ⟨region P D K A,s.source,away.mono_left (inside.trans inter_subset_right),?_⟩
  intro x y h e
  obtain ⟨a,m|m⟩ := s.closed h e
  · exact .inl m
  by_cases n : y ∈ C
  · exact .inr (hit ⟨m,n⟩)
  obtain ⟨z,o,r⟩ := exit y m.2 n
  exact (s.no_return h o ((r.symm.step (Set.disjoint_left.mp s.free (inside h)) a.symm).symm)).elim

/-- At the final row all of T is available for returning to the
unused pin v. No connectivity between opposite collars is needed. -/
def frontier (away : Disjoint K I) (deep : D ∩ T ⊆ I)
    (opposite : nodes B ∩ K ⊆ O)
    (conn : (P.induce T).Connected) (touch : (T ∩ C).Nonempty) :
    Frontier X I A B where
  P := P
  z := v
  U := region P D K A
  clear := s.clear
  start := s.source
  away := away.mono_left (inside.trans inter_subset_right)
  opposite := by
    apply Set.disjoint_left.mpr
    intro x h m
    exact s.no_return h (opposite ⟨m,(inside h).2⟩)
      (Via.refl _ (Set.disjoint_left.mp s.free (inside h)))
  stop := by
    intro x y h e
    obtain ⟨a,m|m⟩ := s.closed h e
    · exact ⟨a,.inl m⟩
    refine ⟨a,.inr ⟨deep m,Via.along
      (induce_union_connected conn.preconnected s.conn.preconnected touch)
      ?_ (.inl m.2) (.inr s.right)⟩⟩
    rintro w (t|c) p
    · exact Set.disjoint_left.mp away (inside p).2 (deep ⟨(inside p).1,t⟩)
    exact Set.disjoint_left.mp s.free (inside p) c

end BendSide

/-- Reverse the order of the sources. Orientation does not affect
a barrier or the ability to return along a frontier. -/
def Frontier.flip (s : Frontier X I A B) : Frontier X I A.reverse B.reverse :=
  {s with
    clear := by
      have h := s.clear.reverse
      rw [List.reverse_append,List.reverse_singleton] at h
      exact h.rotate
    start := by rw [nodes_reverse]; exact s.start
    opposite := by rw [nodes_reverse]; exact s.opposite}

lemma Barrier.flip {L : Set V} (b : Barrier X I A L) : Barrier X I A.reverse L := by
  unfold Barrier
  rw [nodes_reverse]
  exact b

#print axioms Fence
#print axioms Fence.between
#print axioms BendSide
#print axioms BendSide.region
#print axioms BendSide.inside
#print axioms BendSide.source
#print axioms BendSide.closed
#print axioms BendSide.no_return
#print axioms BendSide.barrier
#print axioms BendSide.frontier
#print axioms Frontier.flip
#print axioms Barrier.flip
end GNRS.Strip
