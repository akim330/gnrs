import Proofs.Combinatorics.GNRSEarCrossing

/-!
# A first exit across the guard paths

At most three disjoint guards can meet a prescribed set of three
vertices. In a local disk every connection touching the core but
avoiding a guard has all its rim contacts between the ends of that
guard. A connection to the other arc would thus alternate with every
untouched guard.
-/

noncomputable section
namespace GNRS.Ear
open SimpleGraph Disc Set List

variable {V I : Type*} {G : SimpleGraph V} {S D U R X Y : Set V}
    {L C A B O : List V} {k : ℕ}

/-- Every vertex outside D has an outside connection to the rim. -/
def Exits (G : SimpleGraph V) (S D R : Set V) : Prop := Access G (S \ D) R

lemma untouched [Finite V] [Fintype I] {T : I → Set V}
    (apart : ∀ i j, i ≠ j → Disjoint (T i) (T j)) (few : U.ncard ≤ 3) :
    ∃ J : Finset I, Fintype.card I ≤ J.card + 3 ∧ ∀ i ∈ J, Disjoint U (T i) := by
  classical
  let Q := Finset.univ.filter (fun i => (U ∩ T i).Nonempty)
  have q (i) (hi : i ∈ Q) : ∃ x, x ∈ U ∧ x ∈ T i :=
    (Finset.mem_filter.mp hi).2
  have bound : Q.card ≤ U.ncard := by
    have ex (i : Q) : ∃ x : U, x.val ∈ T i.val := by
      obtain ⟨x,u,v⟩ := q i i.property
      exact ⟨⟨x,u⟩,v⟩
    choose f mem using ex
    have inj : Function.Injective f := by
      intro i j e
      apply Subtype.ext
      by_contra ne
      exact Set.disjoint_left.mp (apart _ _ ne) (e ▸ mem i) (mem j)
    simpa [Set.ncard] using Nat.card_le_card_of_injective f inj
  have card := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Q)
  rw [Finset.card_univ] at card
  refine ⟨Finset.univ \ Q,by omega,?_⟩
  intro i hi
  by_contra bad
  exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,Set.not_disjoint_iff_nonempty_inter.mp bad⟩)

/-- A first exit and its outside continuation can be trimmed so that
the only two contacts with the rim occur on opposite sides of D. -/
lemma exit_thread (s : D ⊆ S) (exit : Exits G S D R)
    (sub : X ⊆ D) (c : (G.induce X).Connected) (start : (X ∩ R).Nonempty)
    {x y : V} (hx : x ∈ X) (sy : y ∈ S) (e : G.Adj x y) (out : y ∉ D) :
    ∃ u ∈ X ∩ R, ∃ v ∈ R \ D, ∃ W ⊆ X ∪ (S \ D), Thread G S R u v W := by
  obtain ⟨z,rz,E,es,ec,ey,ez⟩ := exit y ⟨sy,out⟩
  have conn := connected_induce_union c.preconnected ec.preconnected hx ey e
  have cover : (X ∪ E) ∩ R ⊆ (X ∩ R) ∪ (R \ D) := by
    rintro u ⟨(a|b),r⟩
    · exact .inl ⟨a,r⟩
    exact .inr ⟨r,(es b).2⟩
  have apart : Disjoint (X ∩ R) (R \ D) :=
    Set.disjoint_left.mpr fun _ h t => t.2 (sub h.1)
  obtain ⟨a,ax,ar⟩ := start
  obtain ⟨u,hu,v,hv,W,w,p⟩ := thread_between (X := X ∩ R) (Y := R \ D) (R := R) (union_subset (sub.trans s)
    (es.trans sdiff_subset)) conn ⟨a,.inl ax,ax,ar⟩ ⟨z,.inr ez,rz,(es ez).2⟩
    apart inter_subset_right sdiff_subset cover
  exact ⟨u,hu,v,hv,W,w.trans (Set.union_subset_union Subset.rfl es),p⟩

lemma guard_order {u v z : V} (rot : L ~r ((B ++ C ++ A) ++ O))
    (nd : L.Nodup) (clear : Clear G D (B ++ C ++ A))
    (s : Ladder G S (nodes L) A B k) (contained : s.tracks ⊆ D)
    (sub : X ⊆ D) (c : (G.induce X).Connected)
    (zx : z ∈ X) (zc : z ∈ C) (ux : u ∈ X) (inward : u ∈ B ++ C ++ A) (vo : v ∈ O)
    (i : Fin k) (off : Disjoint X (s.bar i)) :
    Subcycle [u,s.x i,v,s.y i] L := by
  have pos : [s.y i,z,s.x i] <+ B ++ C ++ A :=
    ((List.singleton_sublist.mpr (s.right i)).append (List.singleton_sublist.mpr zc)).append
      (List.singleton_sublist.mpr (s.left i))
  have path := s.path i
  have pair : Pair G D (s.y i) z (s.x i) u :=
    ⟨_,_,(s.support i).trans contained,sub,path.conn,c,off.symm,path.right,path.left,zx,ux⟩
  have local_nd := (rot.nodup_iff.mp nd).sublist (List.sublist_append_left ..)
  have kept := must_stay (Y := []) local_nd (by simpa using clear) pos pair (by simpa using inward)
  have q : Subcycle [s.y i,u,s.x i,v] ((B ++ C ++ A) ++ O) :=
    ⟨_,List.IsRotated.refl _,kept.append (List.singleton_sublist.mpr vo)⟩
  exact q.turn.rotated rot.symm

#print axioms Exits
#print axioms untouched
#print axioms exit_thread
#print axioms guard_order
end GNRS.Ear
