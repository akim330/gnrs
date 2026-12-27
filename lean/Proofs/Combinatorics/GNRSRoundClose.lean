import Proofs.Combinatorics.GNRSRoundArcs
import Proofs.Combinatorics.GNRSDiscMinimal

/-!
# Closing the first arc with an internal path

A link may be a single chord. Otherwise its internal vertices
can be taken inside its given reserve and off the whole circuit.
The new circuit retains the first arc. Its predecessor at the
initial vertex lies on the returning path and is on neither
open arc of the old circuit.
-/

noncomputable section
open scoped Classical
namespace GNRS.Round
open SimpleGraph Disc Column Spin Set

variable {V : Type*} {G H : SimpleGraph V}
  {x y z a b c d u v : V} {L M P Q : List V} {A B S T : Set V}

open List
variable {O W : List V}

/-- Shorten within the permitted interior. -/
lemma route (ne : a ≠ c) (p : Link H T c a) :
    ∃ W, Line H c a (Depth.segment c W a) ∧ nodes W ⊆ T := by
  let U := insert c (insert a T)
  have conn : Via H U c a :=
    (p.mono (show T ⊆ U from fun _ h => .inr (.inr h))).via (.inl rfl) (.inr (.inl rfl))
  obtain ⟨P,l,s⟩ := conn.line
  obtain ⟨W,rfl⟩ := path_form l.first l.last ne.symm
  refine ⟨W,l,?_⟩
  obtain ⟨u,r⟩ := List.nodup_cons.mp l.nd
  intro x hx
  have m : x ∈ W := hx
  rcases s (show x ∈ nodes (c :: (W ++ [a])) by simp [m]) with h|h|h
  · exact (u (List.mem_append_left _ ((show x = c from h) ▸ m))).elim
  · exact ((List.nodup_append'.mp r).2.2 m (by simp [show x = a from h])).elim
  exact h

namespace Split

variable (s : Split L a c M O) (w : Line H c a (Depth.segment c W a))
  (away : Disjoint (nodes W) (nodes L))

include s w away

lemma replace : Split (Depth.segment a M c ++ W) a c M W := by
  have nw : W.Nodup := (List.nodup_append'.mp (List.nodup_cons.mp w.nd).2).1
  exact ⟨List.IsRotated.refl _,List.nodup_append'.mpr
    ⟨s.simple,nw,fun _ h k => Set.disjoint_left.mp away k (s.sub h)⟩⟩

lemma closed (C : Circuit G L) (incl : H ≤ G) (bM : b ∈ M) :
    Circuit G (Depth.segment a M c ++ W) := by
  have m := s.replace w away
  refine ⟨m.nd,?_,?_⟩
  · have := List.length_pos_of_mem bM
    simp only [Depth.segment,List.length_cons,List.length_append,List.length_nil]
    omega
  intro x y e
  rcases (next_split m.nd ⟨_,rfl⟩ ⟨a :: M,rfl⟩ s.ne).mp e with h|h
  · exact C.edge (s.left h)
  exact incl (h.rel w.chain)

/-- The returning edge reaches a either directly from c or
from the final interior vertex of the chosen path. -/
lemma arrival :
    ∃ y, Next (Depth.segment a M c ++ W) y a ∧ H.Adj a y ∧ y ∉ O ∧ y ∉ M := by
  have pick : ∃ y, (y = c ∨ y ∈ W) ∧ Step (Depth.segment c W a) y a := by
    by_cases h : W = []
    · subst W
      exact ⟨c,.inl rfl,[],[],rfl⟩
    let y := W.getLast h
    have eq : W = W.dropLast ++ [y] := (List.dropLast_append_getLast h).symm
    refine ⟨y,.inr (List.getLast_mem h),c :: W.dropLast,[],?_⟩
    unfold Depth.segment
    conv => lhs; rw [eq]
    simp
  obtain ⟨y,m,h⟩ := pick
  refine ⟨y,(s.replace w away).right h,(h.rel w.chain).symm,?_⟩
  rcases m with rfl|m
  · exact ⟨s.separate (by simp [Depth.segment]),
      fun k => (List.nodup_append'.mp (List.nodup_cons.mp s.simple).2).2.2 k (by simp)⟩
  have off := Set.disjoint_left.mp away m
  exact ⟨fun k => off (s.other k),fun k => off (s.sub (inside k))⟩

omit w in
lemma apart : Disjoint (nodes O) (nodes (Depth.segment a M c ++ W)) := by
  rw [nodes_append,Set.disjoint_union_right]
  exact ⟨Set.disjoint_left.mpr (fun _ m t => s.separate t m),
    (away.mono_right s.other).symm⟩


#print axioms replace
#print axioms closed
#print axioms arrival
#print axioms apart

end Split
#print axioms route
end GNRS.Round
