import Proofs.Combinatorics.GNRSRoundIncidence
import Proofs.Combinatorics.GNRSDepthInterval

/-!
# Cutting a cyclic listing at a pair of opposite terminals

Record both open arcs. Every vertex strictly inside the first
arc has the same two neighbors before and after replacing the
second arc. At the initial terminal just the predecessor changes.
-/

noncomputable section
open scoped Classical
namespace GNRS.Round
open SimpleGraph Disc Column Spin Set

variable {V : Type*} {G H : SimpleGraph V}
  {x y z a b c d u v : V} {L M P Q : List V} {A B S T : Set V}

open List
variable {O W : List V}

/-- The arc from a to c is closed at both ends. The complementary
arc O is open at both ends. -/
structure Split (L : List V) (a c : V) (M O : List V) : Prop where
  order : L ~r (Depth.segment a M c ++ O)
  nd : L.Nodup

lemma split (nd : L.Nodup) (o : [a,b,c,d] <+ L) :
    ∃ M O, Split L a c M O ∧ b ∈ M ∧ d ∈ O := by
  obtain ⟨l,r,e,_,t⟩ := marked (X := []) (y := a) (Y := [b,c,d]) o
  obtain ⟨M,N,h,u,v⟩ := mark_middle t
  refine ⟨M,N ++ l,⟨?_,nd⟩,u,mem_append_left _ v⟩
  simpa [e,h,Depth.segment] using (List.isRotated_append (l := l) (l' := a :: (M ++ c :: N)))

namespace Split

variable (s : Split L a c M O)
include s

lemma neat : (Depth.segment a M c ++ O).Nodup := s.order.nodup_iff.mp s.nd

lemma simple : (Depth.segment a M c).Nodup := (List.nodup_append'.mp s.neat).1

lemma separate {z : V} (hz : z ∈ Depth.segment a M c) : z ∉ O :=
  (List.nodup_append'.mp s.neat).2.2 hz

lemma ne : a ≠ c := fun eq => (List.nodup_cons.mp s.simple).1 (by simp [eq])

lemma sub : nodes (Depth.segment a M c) ⊆ nodes L := fun _ h =>
  s.order.mem_iff.mpr (List.mem_append_left _ h)

lemma other : nodes O ⊆ nodes L := fun _ h =>
  s.order.mem_iff.mpr (List.mem_append_right _ h)

lemma left (k : Step (Depth.segment a M c) x y) : Next L x y :=
  (k.append_left O).next.rotate s.order.symm

lemma right (k : Step (Depth.segment c O a) x y) : Next L x y :=
  ((next_split s.neat ⟨_,rfl⟩ ⟨a :: M,rfl⟩ s.ne).mpr (.inr k)).rotate s.order.symm

lemma chain (C : Circuit G L) : O.IsChain G.Adj := by
  apply List.isChain_iff_forall_rel_of_append_cons_cons.mpr
  intro x y l r e
  have k : Step O x y := ⟨l,r,e⟩
  exact C.edge (s.right ((k.append_left [a]).append_right [c]))

omit s in
lemma inside (hx : x ∈ M) : x ∈ Depth.segment a M c := by simp [Depth.segment,hx]

omit s in
lemma from_start (h : M ≠ []) : ∃ y ∈ M, Step (Depth.segment a M c) a y := by
  cases M with
  | nil => contradiction
  | cons y m => exact ⟨y,List.mem_cons_self,[],_,rfl⟩

lemma into_start (h : O ≠ []) : ∃ y ∈ O, Next L y a := by
  let y := O.getLast h
  let r := O.dropLast
  have e : O = r ++ [y] := (List.dropLast_append_getLast h).symm
  refine ⟨y,by simp [e],s.right ?_⟩
  exact ⟨c :: r,[],by simp [Depth.segment,e]⟩

lemma middle (h : b ∈ M) :
    ∃ u v, Step (Depth.segment a M c) u b ∧ Step (Depth.segment a M c) b v := by
  have m : b ∈ Depth.segment a M c := inside h
  have ba : b ≠ a := fun e => (List.nodup_cons.mp s.simple).1 (by simp [← e,h])
  have bc : b ≠ c := fun e =>
    (List.nodup_append'.mp (List.nodup_cons.mp s.simple).2).2.2 h (by simp [e])
  obtain ⟨v,r⟩ := Step.out m ⟨a :: M,rfl⟩ bc
  obtain ⟨u,l⟩ := Step.out (List.mem_reverse.mpr m) ⟨(M ++ [c]).reverse,by rw [Depth.segment,List.reverse_cons]⟩ ba
  exact ⟨u,v,by simpa using l.reverse,r⟩


#print axioms neat
#print axioms simple
#print axioms separate
#print axioms ne
#print axioms sub
#print axioms other
#print axioms left
#print axioms right
#print axioms chain
#print axioms inside
#print axioms from_start
#print axioms into_start
#print axioms middle

end Split
#print axioms split
#print axioms Split
end GNRS.Round
