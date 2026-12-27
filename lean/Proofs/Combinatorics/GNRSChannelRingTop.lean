import Proofs.Combinatorics.GNRSChannelRingLayout

/-!
# Following the upper side through spare columns

Only the extension from each outer pin to the spare gate is
on the first wheel. The disjointness proof uses strict column
inequalities for those two intervals and the two stems, and
strict depth for the long arc on the far wheel.
-/

namespace GNRS.Flat.Channel.Fan.Layout
open SimpleGraph Set Disc List Depth.Strip

variable {V : Type*} {G : SimpleGraph V} {n D a b d : ℕ}
  {U : Channel G n D} {o i g h k t j u : Fin n} {x y : ℕ → Fin n}
  {A B O I P Q : List V}

variable (f : Layout U o a d x y i g h k t j)
  (outer : (U.wheel a).rim ~r two (U.start a i) A (U.start a j) B)
  (inner : (U.wheel b).rim ~r two (U.stop (b-1) i) O (U.stop (b-1) j) I)
  (s : U.SpanAt a A g h k t)

/-- The five successive constituent paths of the upper side. -/
theorem top_nodes :
    nodes (Depth.segment (U.stop (a-1) t) (U.sectorTop a b i j O P Q s) (U.stop (a-1) g)) =
    (nodes (Depth.segment (U.stop (a-1) t) s.after (U.start a j)) ∪
      nodes (Depth.segment (U.start a j) Q (U.stop (b-1) j))) ∪
    (nodes (Depth.segment (U.stop (b-1) i) O (U.stop (b-1) j)) ∪
      nodes (Depth.segment (U.start a i) P (U.stop (b-1) i))) ∪
    nodes (Depth.segment (U.start a i) s.before (U.stop (a-1) g)) := by
  rw [sectorTop,s.upper_nodes,← Depth.Strip.reverse,← Depth.Strip.reverse,
    nodes_reverse,nodes_reverse]

include f inner

theorem top_contact (hb : 1 ≤ b) (bd : b ≤ D)
    (lo : offset o h < offset o u) (hi : offset o u < offset o k) :
    U.stop (b-1) u ∈ Depth.segment (U.stop (a-1) t)
      (U.sectorTop a b i j O P Q s) (U.stop (a-1) g) := by
  rw [← mem_nodes,top_nodes]
  have m := (U.wheel b).between_inner o ((f.ig.trans f.gh).trans lo)
    (hi.trans (f.kt.trans f.tj)) (U.stop_block hb bd i) (U.stop_block hb bd j)
      inner (U.stop_block hb bd u)
  exact .inl (.inr (.inl (List.mem_cons_of_mem _ (List.mem_append_left _ m))))

include outer

theorem high (ab : a+d < b) (bd : b ≤ D)
    (west : nodes (Depth.segment (U.start a i) P (U.stop (b-1) i)) ⊆ U.privatePath a b i)
    (east : nodes (Depth.segment (U.start a j) Q (U.stop (b-1) j)) ⊆ U.privatePath a b j) :
    Disjoint (U.sector o a d (x d) (y d))
      (nodes (Depth.segment (U.stop (a-1) t) (U.sectorTop a b i j O P Q s) (U.stop (a-1) g))) := by
  rw [top_nodes]
  apply sector_top ab bd
  rintro z (((m|m)|(m|m))|m)
  · obtain ⟨v,l,_,h⟩ := (U.wheel a).between_outer o f.tj (f.site t) (U.first _ (by omega) j)
      (s.tail outer) m
    exact .inr ⟨v,.inr (f.yt.trans_le l),.inr ⟨a,le_rfl,by omega,.inl h⟩⟩
  · exact .inr ⟨j,.inr f.right,east m⟩
  · obtain ⟨v,_,_,h⟩ := (U.wheel b).between_outer o f.ij (U.stop_block (by omega) bd i)
      (U.stop_block (by omega) bd j) inner m
    exact .inl ((U.wheel b).sub v h)
  · exact .inr ⟨i,.inl f.left,west m⟩
  obtain ⟨v,_,r,h⟩ := (U.wheel a).between_outer o f.ig (U.first _ (by omega) i) (f.site g)
    (s.head outer) m
  exact .inr ⟨v,.inl (r.trans_lt f.gx),.inr ⟨a,le_rfl,by omega,.inl h⟩⟩

#print axioms top_nodes
#print axioms top_contact
#print axioms high

end GNRS.Flat.Channel.Fan.Layout
