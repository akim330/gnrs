import Proofs.Combinatorics.GNRSChannelRingTraversal

/-!
# Rings assembled from two or four alternating tiles

One sector and one tight strip tile give the two-tile ring.
Two sectors and two tight strip tiles give the four-tile ring.
In both cases one old sector supplies every new radial column.
The returned rows have exactly the prescribed vertex sets.
-/

namespace GNRS.Tiles.Tiled
open SimpleGraph Set Disc List Depth.Strip Flat

variable {V : Type*} [Finite V] {G H J K : SimpleGraph V}
  {a b c d e f g h : V} {U W O L X M Y A N B I P : List V} {q k : ℕ}
  {S T D E : Set V} {x y z w : ℕ → V} {R : Tiled G S a U b W c O d L q k x y}

theorem around_two (safe : R.Protected)
    (F : Traversal H T b X a L.reverse d Y c W.reverse q y x) (tight : F.Tight)
    (meet : S ∩ T = nodes (Depth.segment b W c) ∪ nodes (Depth.segment d L a))
    (bottom : 0 < U.length + X.length) (top : 0 < O.length + Y.length) :
    let H' := G ⊔ tile H T (four b X a L.reverse d Y c W.reverse)
    Ring H' (S ∪ T) (two a U b X) (two c O d Y) ∧
    Biconnected H' (S ∪ T) ∧
    ∃ C : Channel H' k q,
      Crossing C (S ∪ T) (nodes (two a U b X)) (nodes (two c O d Y)) ∧
      C.start = R.window.start ∧ C.stop = R.window.stop ∧ C.mid = R.window.mid ∧
      ∀ i ≤ q, nodes (C.wheel i).rim = nodes (R.rails.path i) ∪ nodes (F.rails.path i) ∧
        ∀ j, R.window.block i j <+: (C.wheel i).block j := by
  obtain ⟨_,p⟩ := F.patch
  obtain ⟨h,b,C,s,u,v,t,k⟩ := close_safe safe p F.rails meet bottom top
    (.inl tight.2) (.inr tight.1) F.clear
  exact ⟨h,b,C,s,u,v,t,fun i hi => ⟨(k i hi).1,(k i hi).2.1⟩⟩

theorem around_four (safe : R.Protected)
    (F : Traversal H T b X e M f Y c W.reverse q y z)
    (Q : Traversal J D e A g N h B f M.reverse q z w)
    (Z : Traversal K E g I a L.reverse d P h N.reverse q w x)
    (front : F.Tight) (back : Z.Tight)
    (one : S ∩ T = nodes (Depth.segment b W c))
    (two' : T ∩ D = nodes (Depth.segment e M f))
    (three : D ∩ E = nodes (Depth.segment g N h))
    (four' : S ∩ E = nodes (Depth.segment d L a))
    (odd : Disjoint S D) (even : Disjoint T E) :
    let H' := G ⊔ tile H T (four b X e M f Y c W.reverse) ⊔
      tile J D (four e A g N h B f M.reverse) ⊔ tile K E (four g I a L.reverse d P h N.reverse)
    let S' := S ∪ T ∪ D ∪ E
    let lower := two a ((U ++ b :: X) ++ e :: A) g I
    let upper := two h (B ++ f :: (Y ++ c :: O)) d P
    Ring H' S' lower upper ∧ Biconnected H' S' ∧
    ∃ C : Channel H' k q, Crossing C S' (nodes lower) (nodes upper) ∧
      C.start = R.window.start ∧ C.stop = R.window.stop ∧ C.mid = R.window.mid ∧
      ∀ i ≤ q, nodes (C.wheel i).rim = nodes (R.rails.path i) ∪ nodes (F.rails.path i) ∪
        nodes (Q.rails.path i) ∪ nodes (Z.rails.path i) ∧
        ∀ j, R.window.block i j <+: (C.wheel i).block j := by
  obtain ⟨_,p⟩ := F.patch
  obtain ⟨_,v⟩ := Q.patch
  have j : (S ∪ T) ∩ D = nodes (Depth.segment e M f) := by
    rw [Set.union_inter_distrib_right,Set.disjoint_iff_inter_eq_empty.mp odd,two',empty_union]
  have m : (S ∪ T ∪ D) ∩ E = nodes (Depth.segment g N h) ∪ nodes (Depth.segment d L a) := by
    rw [Set.union_inter_distrib_right,Set.union_inter_distrib_right,
      Set.disjoint_iff_inter_eq_empty.mp even,four',three,union_empty,Set.union_comm]
  obtain ⟨T₁,s₁,_,r,b₁,t₁,v₁,m₁,l₁⟩ :=
    extend_safe safe p F.rails one (.inr front.1) F.clear
  obtain ⟨T₂,s₂,_,_,b₂,t₂,v₂,m₂,l₂⟩ :=
    extend_safe s₁ v Q.rails j (.inl (r front.2)) Q.clear
  obtain ⟨h,b,C,s,t,v,m,l⟩ := around_two s₂ Z back m (by simp) (by simp)
  refine ⟨h,b,C,s,t.trans (t₂.trans t₁),v.trans (v₂.trans v₁),m.trans (m₂.trans m₁),?_⟩
  intro i hi
  rw [(l i hi).1,(l₂ i hi).2.2,(l₁ i hi).2.2,← b₁,← b₂]
  exact ⟨rfl,(l i hi).2⟩

#print axioms around_two
#print axioms around_four
end GNRS.Tiles.Tiled
