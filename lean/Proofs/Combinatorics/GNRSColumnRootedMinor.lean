import Proofs.Combinatorics.GNRSColumnRootedClusters

/-!
# The two obstructions to splitting a contracted edge

Take the two-connected remainder after deleting x,y and contract it
to the designated terminals. On three vertices two-connectivity forces
a triangle. On four vertices each missing side would force *both*
diagonals. When those diagonals cannot be linked disjointly, all four
sides are therefore present. Adding x,y gives actual models of the two
forbidden minors in the graph before any contraction.
-/

noncomputable section
namespace GNRS.Column
open SimpleGraph Set Problem Trace

variable {V : Type*} {G : SimpleGraph V} {S U : Set V} {a b c d x y : V}
  {B : V → Set V}

namespace Clusters

/-- An outside vertex is disjoint from every chosen piece. -/
lemma outside (h : Clusters G S U B) (hx : x ∉ S) (ha : a ∈ U) : Disjoint {x} (B a) :=
  Set.disjoint_singleton_left.mpr fun e => hx (h.loc a ha e)

/-- Retention of terminal a lifts edges straight to its branch. -/
lemma enter (h : Clusters G S U B) (ha : a ∈ U) (e : G.Adj x a) : Touches G {x} (B a) :=
  ⟨x,rfl,a,h.contains a ha,e⟩

/-- The two diagonals of the four-terminal minor cannot both be
present when the original graph has no pair of disjoint links. -/
lemma not_both (h : Clusters G S U B) (ha : a ∈ U) (hb : b ∈ U)
    (hc : c ∈ U) (hd : d ∈ U) (ab : a ≠ b) (ad : a ≠ d) (bc : b ≠ c) (cd : c ≠ d)
    (nl : ¬ LinkedPair G S a b c d)
    (ac : Touches G (B a) (B c)) (bd : Touches G (B b) (B d)) : False := by
  obtain ⟨p,hp,q,hq,e⟩ := ac
  obtain ⟨r,hr,s,hs,f⟩ := bd
  apply nl
  refine ⟨B a ∪ B c,B b ∪ B d,union_subset (h.loc a ha) (h.loc c hc),
    union_subset (h.loc b hb) (h.loc d hd),
    connected_induce_union (h.conn a ha).preconnected (h.conn c hc).preconnected hp hq e,
    connected_induce_union (h.conn b hb).preconnected (h.conn d hd).preconnected hr hs f,
    ?_,.inl (h.contains a ha),.inl (h.contains b hb),.inr (h.contains c hc),.inr (h.contains d hd)⟩
  exact Set.disjoint_union_left.mpr ⟨Set.disjoint_union_right.mpr
    ⟨h.apart a ha b hb ab,h.apart a ha d hd ad⟩, Set.disjoint_union_right.mpr
    ⟨h.apart c hc b hb bc.symm,h.apart c hc d hd cd⟩⟩

variable [Fintype V]

/-- After one deletion a surviving vertex has a neighbor whenever
at least two vertices remain. -/
lemma other (h : Clusters G S U B) (ha : a ∈ U) (hb : b ∈ U)
    (ab : a ≠ b) (ad : a ≠ d) (bd : b ≠ d) :
    ∃ v ∈ U, v ≠ a ∧ v ≠ d ∧ Touches G (B a) (B v) := by
  have ma : a ∈ U \ {d} := ⟨ha,ad⟩
  have mb : b ∈ U \ {d} := ⟨hb,bd⟩
  have size : 2 ≤ (U \ {d}).ncard := by
    by_contra! small
    exact ab (ncard_le_one_iff_subsingleton.mp (by omega : (U \ {d}).ncard ≤ 1) ma mb)
  obtain ⟨v,hv,e⟩ := neighbor_on (h.two {d} (by simp)) size ma
  exact ⟨v,hv.1,e.ne.symm,hv.2,e.2⟩

/-- A vertex cut of size one would separate missing adjacent terminals
unless the diagonal from the first endpoint is available. -/
lemma diagonal (h : Clusters G S U B) (sub : U ⊆ {a,b,c,d})
    (ha : a ∈ U) (hb : b ∈ U) (ab : a ≠ b) (ad : a ≠ d) (bd : b ≠ d)
    (miss : ¬ Touches G (B a) (B b)) : Touches G (B a) (B c) := by
  obtain ⟨v,hv,va,vd,t⟩ := h.other ha hb ab ad bd
  have mem := sub hv
  simp only [mem_insert_iff,mem_singleton_iff] at mem
  rcases mem with rfl|rfl|rfl|rfl
  · exact (va rfl).elim
  · exact (miss t).elim
  · exact t
  · exact (vd rfl).elim

/-- Every side of a three-terminal minor is forced. -/
lemma triangle (h : Clusters G S U B) (sub : U ⊆ {a,b,c})
    (ha : a ∈ U) (hb : b ∈ U) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    Touches G (B a) (B b) := by
  obtain ⟨v,hv,va,vc,t⟩ := h.other ha hb ab ac bc
  have mem := sub hv
  simp only [mem_insert_iff,mem_singleton_iff] at mem
  rcases mem with rfl|rfl|rfl
  · exact (va rfl).elim
  · exact t
  · exact (vc rfl).elim

end Clusters

variable [Fintype V]

/-- Three common neighbors would give K₅ by taking the two singleton
branches and the three-terminal triangle in the remainder. -/
theorem no_shared_three (ex : TwoExcluded G) (edge : G.Adj x y) (hx : x ∉ S) (hy : y ∉ S)
    (two : Robust G S 2) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (xa : G.Adj x a) (xb : G.Adj x b) (xc : G.Adj x c)
    (ya : G.Adj y a) (yb : G.Adj y b) (yc : G.Adj y c) : False := by
  let U : Set V := {a,b,c}
  have m : a ∈ U := by simp [U]
  have n : b ∈ U := by simp [U]
  have p : c ∈ U := by simp [U]
  have sz : 2 ≤ U.ncard := by
    by_contra! small
    exact ab (ncard_le_one_iff_subsingleton.mp (by omega : U.ncard ≤ 1) m n)
  obtain ⟨B,h⟩ := Clusters.rooted two (show U ⊆ S by simp [U,insert_subset_iff,singleton_subset_iff,ha,hb,hc]) sz
  have e := h.triangle (c := c) Subset.rfl m n ab ac bc
  have f := h.triangle (c := b) (by simp [U,insert_subset_iff,singleton_subset_iff]) m p ac ab bc.symm
  have g := h.triangle (c := a) (by simp [U,insert_subset_iff,singleton_subset_iff]) n p bc ab.symm ac.symm
  have xy : Touches G {x} {y} := ⟨x,rfl,y,rfl,edge⟩
  have dis : Disjoint ({x} : Set V) {y} := by simpa using edge.ne
  let D : Fin 5 → Set V := Fin.cases {x} (Fin.cases {y} (Fin.cases (B a)
    (Fin.cases (B b) (fun _ => B c))))
  apply ex.1
  refine ⟨D,?_,?_,?_⟩
  · intro i
    fin_cases i
    · exact induce_one G x
    · exact induce_one G y
    · exact h.conn _ m
    · exact h.conn _ n
    · exact h.conn _ p
  · intro i j ne
    fin_cases i <;> fin_cases j
    · exact (ne rfl).elim
    · exact dis
    · exact h.outside hx m
    · exact h.outside hx n
    · exact h.outside hx p
    · exact dis.symm
    · exact (ne rfl).elim
    · exact h.outside hy m
    · exact h.outside hy n
    · exact h.outside hy p
    · exact (h.outside hx m).symm
    · exact (h.outside hy m).symm
    · exact (ne rfl).elim
    · exact h.apart _ m _ n ab
    · exact h.apart _ m _ p ac
    · exact (h.outside hx n).symm
    · exact (h.outside hy n).symm
    · exact h.apart _ n _ m ab.symm
    · exact (ne rfl).elim
    · exact h.apart _ n _ p bc
    · exact (h.outside hx p).symm
    · exact (h.outside hy p).symm
    · exact h.apart _ p _ m ac.symm
    · exact h.apart _ p _ n bc.symm
    · exact (ne rfl).elim
  · intro i j adj
    fin_cases i <;> fin_cases j
    · exact (adj.ne rfl).elim
    · exact xy
    · exact h.enter m xa
    · exact h.enter n xb
    · exact h.enter p xc
    · exact xy.symm
    · exact (adj.ne rfl).elim
    · exact h.enter m ya
    · exact h.enter n yb
    · exact h.enter p yc
    · exact (h.enter m xa).symm
    · exact (h.enter m ya).symm
    · exact (adj.ne rfl).elim
    · exact e
    · exact f
    · exact (h.enter n xb).symm
    · exact (h.enter n yb).symm
    · exact e.symm
    · exact (adj.ne rfl).elim
    · exact g
    · exact (h.enter p xc).symm
    · exact (h.enter p yc).symm
    · exact f.symm
    · exact g.symm
    · exact (adj.ne rfl).elim

/-- Among four distinct terminals in circular order, contacts to x
and y cannot alternate. The two diagonals would link opposite pairs.
Every missing side forces both diagonals, so the remaining possibility
is a cycle. Then x,b,d and y,a,c give the two sides of K₃,₃. -/
theorem no_alternating (ex : TwoExcluded G) (edge : G.Adj x y) (hx : x ∉ S) (hy : y ∉ S)
    (two : Robust G S 2) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (xa : G.Adj x a) (yb : G.Adj y b) (xc : G.Adj x c) (yd : G.Adj y d)
    (nl : ¬ LinkedPair G S a b c d) : False := by
  let U : Set V := {a,b,c,d}
  have m : a ∈ U := by simp [U]
  have n : b ∈ U := by simp [U]
  have p : c ∈ U := by simp [U]
  have q : d ∈ U := by simp [U]
  have sz : 2 ≤ U.ncard := by
    by_contra! small
    exact ab (ncard_le_one_iff_subsingleton.mp (by omega : U.ncard ≤ 1) m n)
  have sub : U ⊆ S := by simp [U,insert_subset_iff,singleton_subset_iff,ha,hb,hc,hd]
  obtain ⟨B,h⟩ := Clusters.rooted two sub sz
  -- Deleting the fourth vertex isolates the diagonal choice at each end.
  have wall := h.not_both m n p q ab ad bc cd nl
  have ba : Touches G (B b) (B a) := by
    by_contra no
    apply wall
    · exact h.diagonal (c := c) Subset.rfl m n
        ab ad bd (fun t => no t.symm)
    · exact h.diagonal (c := d) (by simp [U,insert_subset_iff,singleton_subset_iff]) n m
        ab.symm bc ac no
  have bc' : Touches G (B b) (B c) := by
    by_contra no
    apply wall
    · exact (h.diagonal (c := a) (by simp [U,insert_subset_iff,singleton_subset_iff]) p n
        bc.symm cd bd (fun t => no t.symm)).symm
    · exact h.diagonal (c := d) (by simp [U,insert_subset_iff,singleton_subset_iff]) n p
        bc ab.symm ac.symm no
  have da : Touches G (B d) (B a) := by
    by_contra no
    apply wall
    · exact h.diagonal (c := c) (by simp [U,insert_subset_iff,singleton_subset_iff]) m q
        ad ab bd.symm (fun t => no t.symm)
    · exact (h.diagonal (c := b) (by simp [U,insert_subset_iff,singleton_subset_iff]) q m
        ad.symm cd.symm ac no).symm
  have dc : Touches G (B d) (B c) := by
    by_contra no
    apply wall
    · exact (h.diagonal (c := a) (by simp [U,insert_subset_iff,singleton_subset_iff]) p q
        cd bc.symm bd.symm (fun t => no t.symm)).symm
    · exact (h.diagonal (c := b) (by simp [U,insert_subset_iff,singleton_subset_iff]) q p
        cd.symm ad.symm ac.symm no).symm
  let L : Fin 3 → Set V := Fin.cases {x} (Fin.cases (B b) (fun _ => B d))
  let R : Fin 3 → Set V := Fin.cases {y} (Fin.cases (B a) (fun _ => B c))
  have side (i j : Fin 3) : Touches G (L i) (R j) := by
    fin_cases i <;> fin_cases j
    · exact ⟨x,rfl,y,rfl,edge⟩
    · exact h.enter m xa
    · exact h.enter p xc
    · exact (h.enter n yb).symm
    · exact ba
    · exact bc'
    · exact (h.enter q yd).symm
    · exact da
    · exact dc
  have cross (i j : Fin 3) : Disjoint (L i) (R j) := by
    fin_cases i <;> fin_cases j
    · exact Set.disjoint_singleton.mpr edge.ne
    · exact h.outside hx m
    · exact h.outside hx p
    · exact (h.outside hy n).symm
    · exact h.apart _ n _ m ab.symm
    · exact h.apart _ n _ p bc
    · exact (h.outside hy q).symm
    · exact h.apart _ q _ m ad.symm
    · exact h.apart _ q _ p cd.symm
  apply ex.2
  refine ⟨Sum.elim L R, ?_, ?_, ?_⟩
  · rintro (i|i) <;> fin_cases i
    · exact induce_one G x
    · exact h.conn _ n
    · exact h.conn _ q
    · exact induce_one G y
    · exact h.conn _ m
    · exact h.conn _ p
  · rintro (i|i) (j|j) ne
    · fin_cases i <;> fin_cases j
      · exact (ne rfl).elim
      · exact h.outside hx n
      · exact h.outside hx q
      · exact (h.outside hx n).symm
      · exact (ne rfl).elim
      · exact h.apart _ n _ q bd
      · exact (h.outside hx q).symm
      · exact h.apart _ q _ n bd.symm
      · exact (ne rfl).elim
    · exact cross i j
    · exact (cross j i).symm
    · fin_cases i <;> fin_cases j
      · exact (ne rfl).elim
      · exact h.outside hy m
      · exact h.outside hy p
      · exact (h.outside hy m).symm
      · exact (ne rfl).elim
      · exact h.apart _ m _ p ac
      · exact (h.outside hy p).symm
      · exact h.apart _ p _ m ac.symm
      · exact (ne rfl).elim
  · rintro (i|i) (j|j) e
    · simp at e
    · exact side i j
    · exact (side j i).symm
    · simp at e

#print axioms Clusters.outside
#print axioms Clusters.enter
#print axioms Clusters.not_both
#print axioms Clusters.other
#print axioms Clusters.diagonal
#print axioms Clusters.triangle
#print axioms no_shared_three
#print axioms no_alternating
end GNRS.Column
