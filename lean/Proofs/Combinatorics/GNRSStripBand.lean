import Proofs.Combinatorics.GNRSStripEnclose

/-!
# Two separate planar collars give the required band property

An avoiding connected set cannot straddle the banks. If its
contacts are on a common bank, at least one of the two alternating
terminals is strictly between them on that bank. The enclosure
lemma then rules out both other types of connection.
-/

noncomputable section
namespace GNRS.Strip
open SimpleGraph Disc Ear Set List

variable {V : Type*} {X H : SimpleGraph V} {I C : Set V} {A B : List V}
    {a b c d x y : V}

namespace Frontier
variable (f : Frontier X I A B) (g : Frontier X I B A)
include f g

lemma first (conn : (X.induce C).Connected) (off : Disjoint C I)
    (u : a ∈ C) (v : c ∈ C) (order : [a,b,c,d] <+ A ++ B) : BlocksPair X I C b d := by
  rcases split_four order with h|⟨t,h⟩|⟨t,h⟩|⟨t,h⟩|h
  · exact f.bars conn off u v ((by simp : [a,b,c] <+ [a,b,c,d]).trans h) (.inl h)
  · exact f.bars conn off u v t (.inr (.inr h))
  · exact (f.apart conn off u v (t.subset (by simp)) (h.subset (by simp))).elim
  · exact (f.apart conn off u v t (h.subset (by simp))).elim
  exact g.bars conn off u v ((by simp : [a,b,c] <+ [a,b,c,d]).trans h) (.inl h)

lemma second (conn : (X.induce C).Connected) (off : Disjoint C I)
    (u : b ∈ C) (v : d ∈ C) (order : [a,b,c,d] <+ A ++ B) : BlocksPair X I C c a := by
  rcases split_four order with h|⟨t,h⟩|⟨t,h⟩|⟨t,h⟩|h
  · exact f.bars conn off u v ((by simp : [b,c,d] <+ [a,b,c,d]).trans h) (.inr (.inl h))
  · exact (f.apart conn off u v (t.subset (by simp)) h).elim
  · exact (f.apart conn off u v (t.subset (by simp)) (h.subset (by simp))).elim
  · exact g.bars conn off u v h (.inr (.inr t))
  exact g.bars conn off u v ((by simp : [b,c,d] <+ [a,b,c,d]).trans h) (.inr (.inl h))

/-- The order is read after reversing one bank already, so this
argument also works with two different ambient cyclic orders. -/
theorem band (nd : (A ++ B).Nodup) (sub : H ≤ X)
    (away : ∀ ⦃x y⦄, H.Adj x y → x ∉ I) : Route.Band X H I (A ++ B).get := by
  refine ⟨nd.injective_get,?_,sub,away,?_⟩
  · intro i
    rcases List.mem_append.mp (List.get_mem (A ++ B) i) with t|t
    · exact Set.disjoint_left.mp f.away (f.start t)
    exact Set.disjoint_left.mp g.away (g.start t)
  intro i j k l a b C conn off u v
  have order : (i < j ∧ j < k ∧ k < l) ∨ (j < k ∧ k < l ∧ l < i) ∨
      (k < l ∧ l < i ∧ i < j) ∨ (l < i ∧ i < j ∧ j < k) := by
    unfold Bend.Between at a b
    omega
  rcases order with h|h|h|h
  · exact f.first g conn off u v ((four_indices nd).mpr h)
  · exact BlocksPair.symm (f.second g conn off v u ((four_indices nd).mpr h))
  · exact BlocksPair.symm (f.first g conn off v u ((four_indices nd).mpr h))
  exact f.second g conn off u v ((four_indices nd).mpr h)

end Frontier

/-- An avoiding connection from a bank cannot meet the deep side
without touching each of its barriers. -/
lemma Barrier.stop {L : Set V} (s : Barrier X I A L)
    (conn : (X.induce C).Connected) (off : Disjoint L C) (hit : (C ∩ I).Nonempty) :
    Disjoint C (nodes A) := by
  obtain ⟨U,sub,away,step⟩ := s
  obtain ⟨z,m,h⟩ := hit
  apply Set.disjoint_left.mpr
  intro x cx ax
  apply Set.disjoint_left.mp away _ h
  apply propagate conn cx (sub ax) _ m
  intro u _ v hv e t
  exact (step t e).resolve_right (fun r => Set.disjoint_left.mp off r hv)

#print axioms Frontier.first
#print axioms Frontier.second
#print axioms Frontier.band
#print axioms Barrier.stop
end GNRS.Strip
