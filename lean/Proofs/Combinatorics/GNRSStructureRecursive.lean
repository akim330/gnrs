import Proofs.Combinatorics.GNRSStructureSplit

/-!
# From local centers to a decomposition of the whole graph

The local problem need only be solved when no proper separation
can be used to make a small central bag. In particular the prescribed
set then has full size and is well-linked. Child instances always use
the original graph induced on the smaller vertex set. The fill edges
are kept out of those subsequent minor and separator tests.
-/

noncomputable section
open scoped Classical
namespace GNRS.Structure
open SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {W X : Set V} {k : ℕ}
  {Good : Set V → SimpleGraph V → Prop}

/-- No proper split of the request and room left outside it. -/
structure Large (G : SimpleGraph V) (W X : Set V) (k : ℕ) : Prop where
  connected : (G.induce W).Connected
  sub : X ⊆ W
  full : X.ncard = k
  room : 2*k < W.ncard
  no_split : ∀ L R, ¬ Split G W X L R

variable [Finite V]

/-- Enlarge the requested adhesion arbitrarily to meet the fixed
target size. This is done only when there is enough room. -/
theorem enlarge (sub : X ⊆ W) (small : X.ncard ≤ k) (room : k ≤ W.ncard) :
    ∃ Y, X ⊆ Y ∧ Y ⊆ W ∧ Y.ncard = k := by
  obtain ⟨Z,hz,_,size⟩ := Set.exists_subset_ncard_eq
    (show k - X.ncard ≤ (W \ X).ncard by rw [Set.ncard_sdiff sub]; omega)
  refine ⟨X ∪ Z,Set.subset_union_left,Set.union_subset sub (hz.trans Set.sdiff_subset),?_⟩
  rw [Set.ncard_union_eq (Set.disjoint_of_subset_right hz Set.disjoint_sdiff_right),size]
  omega

/-- Strong induction on the region size. The option of an arbitrary
large center is needed only upon failure of the small split step. -/
theorem grow (hk : 0 < k) (small : ∀ B : Set V, B.ncard ≤ 2*k → Good B ⊤)
    (solve : ∀ Y Z, Large G Y Z k → ∃ B H, Center G Y Z k Good B H)
    (conn : (G.induce W).Connected) (sub : X ⊆ W) (size : X.ncard ≤ k) :
    ∃ S : Tree G W k Good, S.Accepts X := by
  induction W using WellFounded.induction (measure (fun Y : Set V => Y.ncard)).wf generalizing X with
  | h W ih =>
    by_cases few : W.ncard ≤ 2*k
    · exact ⟨Tree.one ⊤ (small W few) (fun _ _ _ _ e => e.ne),sub,IsClique.top X⟩
    obtain ⟨Z,xz,zw,full⟩ := enlarge sub size (by omega)
    have central : ∃ B H, Center G W Z k Good B H := by
      by_cases split : ∃ L R, Split G W Z L R
      · obtain ⟨L,R,s⟩ := split
        have ne : Z.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
        exact ⟨_,_,s.center zw ne full.le small⟩
      exact solve W Z ⟨conn,zw,full,by omega,fun L R s => split ⟨L,R,s⟩⟩
    obtain ⟨B,H,b⟩ := central
    have children (C : Set V) (c : Flap G W B C) :
        ∃ T : Tree G (C ∪ rim G B C) k Good, T.Accepts (rim G B C) :=
      ih _ (Set.ncard_lt_ncard (b.joins C c).2.2) c.child
        Set.subset_union_right (b.joins C c).2.1
    obtain ⟨S,top,clique⟩ := b.tree conn children
    exact ⟨S, xz.trans top, clique.subset xz⟩

/-- There is no request at the initial root. -/
theorem global_tree (conn : G.Connected) (hk : 0 < k)
    (small : ∀ B : Set V, B.ncard ≤ 2*k → Good B ⊤)
    (solve : ∀ W X, Large G W X k → ∃ B H, Center G W X k Good B H) :
    Nonempty (Tree G Set.univ k Good) := by
  have gc : (G.induce Set.univ).Connected :=
    (G.induceUnivIso.connected_iff).mpr conn
  obtain ⟨S,_⟩ := grow hk small solve gc (Set.empty_subset _) (by simp)
  exact ⟨S⟩

#print axioms Large
#print axioms enlarge
#print axioms grow
#print axioms global_tree

end GNRS.Structure
