import Proofs.Combinatorics.GNRSDiscLine
import Proofs.Combinatorics.GNRSGridTarget

/-!
# Rerouting one arm at a time

Keep a fixed family of targets in Y. The other ends of the arms
may move freely among the sources S. A move cuts off a suffix and
uses fresh vertices in its place. We track *all* vertices accessible
from S in the complement of any attainable configuration. Outside
this region every arm retains the same vertices in the same order.
-/

noncomputable section
open scoped Classical
namespace GNRS.Route
open SimpleGraph Set Disc List

variable {V ι : Type*} {G : SimpleGraph V} {S Y : Set V} {r : ι → V}
  {x y z : V}

/-- The arm points from a target towards the source and avoids
all targets after the first vertex. Its length may be zero. -/
structure Arm (G : SimpleGraph V) (S Y : Set V) (x : V) where
  tip : V
  source : tip ∈ S
  path : List V
  line : Line G x tip path
  clean : ∀ y ∈ path, y ∈ Y → y = x

/-- Simultaneously occupied routes. -/
structure Rack (G : SimpleGraph V) (S Y : Set V) (r : ι → V) where
  arm : ∀ i, Arm G S Y (r i)
  apart : ∀ i j, i ≠ j → Disjoint (nodes (arm i).path) (nodes (arm j).path)

namespace Rack

variable {P Q W : Rack G S Y r}
  {A B C : List V} {i : ι}

/-- A move leaves every other arm intact. Its two suffixes cannot
meet, including at vertices of S. Either suffix can be empty. -/
def Slide (P Q : Rack G S Y r) : Prop :=
  ∃ i, (∀ j, j ≠ i → Q.arm j = P.arm j) ∧
    ∃ A B C, (P.arm i).path = A ++ B ∧ (Q.arm i).path = A ++ C ∧
      Disjoint (nodes B) (nodes C)

abbrev Moves := Relation.ReflTransGen (Slide (G := G) (S := S) (Y := Y) (r := r))

/-- The vertices lying off every current arm. -/
def free (P : Rack G S Y r) : Set V :=
  {x | ∀ i, x ∉ (P.arm i).path}

/-- Union over the entire space of attainable configurations. -/
def zone (P : Rack G S Y r) : Set V :=
  {x | ∃ Q, Moves P Q ∧ ∃ s ∈ S, Via G Q.free s x}

/-- The abandoned suffix is free in the new state and connected
to its old source. Apply this in both directions. -/
lemma suffix (m : Moves W Q) (same : ∀ j, j ≠ i → Q.arm j = P.arm j)
    (b : (P.arm i).path = A ++ B) (c : (Q.arm i).path = A ++ C)
    (d : Disjoint (nodes B) (nodes C)) : nodes B ⊆ W.zone := by
  intro x hx
  have h := (P.arm i).line
  rw [b] at h
  have ne := List.ne_nil_of_mem (mem_nodes.mp hx)
  refine ⟨Q,m,_,(P.arm i).source,
    Via.along (chain_connected h.chain.right_of_append ne) ?_ (h.finish_right ne) hx⟩
  intro y hy j hj
  by_cases ji : j = i
  · subst j
    rw [c] at hj
    rcases List.mem_append.mp hj with ha|hc
    · exact h.nd.disjoint ha hy
    exact Set.disjoint_left.mp d hy hc
  rw [same j ji] at hj
  apply Set.disjoint_left.mp (P.apart j i ji) hj
  rw [b]
  exact List.mem_append.mpr (.inr hy)

/-- Permanent vertices in their original order, using the zone of W
even when inspecting the arm in a later configuration P. -/
def fixed (W P : Rack G S Y r) (i : ι) :=
  (P.arm i).path.filter (fun x => decide (x ∉ W.zone))

lemma erase_zone (h : nodes B ⊆ W.zone) :
    B.filter (fun x => decide (x ∉ W.zone)) = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro x hx
  simp [h (mem_nodes.mpr hx)]

/-- A sequence of allowed changes preserves the permanent sublist
on each arm, with its label. -/
lemma invariant (h : Moves W Q) (j : ι) : W.fixed Q j = W.fixed W j := by
  induction h with
  | refl => rfl
  | @tail P Q m s ih =>
    have m' : Moves W Q := m.tail s
    obtain ⟨i,same,A,B,C,b,c,d⟩ := s
    rw [← ih]
    unfold fixed
    by_cases ji : j = i
    · subst j
      have b' := suffix m' same b c d
      have c' := suffix m (fun j n => (same j n).symm) c b d.symm
      rw [b,c,List.filter_append,List.filter_append,erase_zone b',erase_zone c']
    rw [same j ji]


#print axioms suffix
#print axioms erase_zone
#print axioms invariant

end Rack
end GNRS.Route
