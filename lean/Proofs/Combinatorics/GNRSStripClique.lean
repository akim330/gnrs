import Proofs.Combinatorics.GNRSStripBanks

/-!
# Disjoint crossed windows force a clique minor

Stack the contracted banks, absorb the links into the last upper
row, and apply the paired-grid clique theorem. This step is the same
for the twisted and untwisted orderings of the original two banks.
-/

noncomputable section
namespace GNRS.Strip.Banks
open SimpleGraph Disc Set

variable {V : Type*} {G : SimpleGraph V} {D : Set V} {p q w : ℕ}
  (B : Banks G D p w) (A : Links G D B.front w q) {i j r u : ℕ}

def slab (i r : ℕ) :=
  if r ≤ 2*p then B.row A true i (2*p-r) else B.row A false i (r-(2*p+1))

lemma slab_conn (hi : i < 2*q) (hr : r ≤ 4*p+1) :
    (G.induce (B.slab A i r)).Connected := by
  by_cases h : r ≤ 2*p
  · rw [slab,ite_eq_left h]
    exact B.connected A _ hi (by omega)
  rw [slab,ite_eq_right h]
  exact B.connected A _ hi (by omega)

lemma slab_off (hi : i < 2*q) (hr : r ≤ 4*p+1) : Disjoint D (B.slab A i r) := by
  unfold slab
  split <;> exact B.outside A _ hi (by omega)

lemma slab_dis (hi : i < 2*q) (hj : j < 2*q) (hr : r ≤ 4*p+1) (hu : u ≤ 4*p+1)
    (ne : i ≠ j ∨ r ≠ u) : Disjoint (B.slab A i r) (B.slab A j u) := by
  unfold slab
  split_ifs
  · exact B.separate A hi hj (by omega) (by omega) (.inr (by omega))
  · exact B.separate A hi hj (by omega) (by omega) (.inl (by decide))
  · exact B.separate A hi hj (by omega) (by omega) (.inl (by decide))
  exact B.separate A hi hj (by omega) (by omega) (.inr (by omega))

lemma slab_vert (hi : i < 2*q) (hr : r < 4*p+1) (ne : r ≠ 2*p) :
    Touch G (B.slab A i r) (B.slab A i (r+1)) := by
  by_cases h : r < 2*p
  · rw [slab,slab,ite_eq_left h.le,ite_eq_left (show r+1 ≤ 2*p from h),
      show 2*p-r = 2*p-(r+1)+1 by omega]
    exact (B.vertical A _ hi (by omega)).symm
  rw [slab,slab,ite_eq_right (show ¬r ≤ 2*p by omega),
    ite_eq_right (show ¬r+1 ≤ 2*p by omega),show r+1-(2*p+1) = r-(2*p+1)+1 by omega]
  exact B.vertical A _ hi (by omega)

lemma slab_hor (hi : i+1 < 2*q) (hr : r ≤ 4*p+1) :
    Touch G (B.slab A i r) (B.slab A (i+1) r) := by
  unfold slab
  split <;> exact B.horizontal A _ hi (by omega)

/-- Absorb the connecting threads into the upper bank only. -/
def stack (i r : ℕ) :=
  if r = 2*p then B.slab A i r ∪ A.thread i else B.slab A i r

lemma slab_sub (i r : ℕ) : B.slab A i r ⊆ B.stack A i r := by
  unfold stack
  split
  · exact subset_union_left
  exact Subset.rfl

lemma thread_sub (i : ℕ) : A.thread i ⊆ B.stack A i (2*p) := by
  rw [stack,ite_eq_left rfl]
  exact subset_union_right

lemma bot_sub (i : ℕ) :
    B.front false (A.col false i) ⊆ B.stack A i (2*p+1) := by
  refine Subset.trans ?_ (B.slab_sub A i _)
  rw [slab,ite_eq_right (show ¬ 2*p+1 ≤ 2*p by omega),Nat.sub_self]
  exact B.part A false i 0

lemma stack_conn (hi : i < 2*q) (hr : r ≤ 4*p+1) :
    (G.induce (B.stack A i r)).Connected := by
  by_cases h : r = 2*p
  · subst r
    rw [stack,ite_eq_left rfl,slab,ite_eq_left le_rfl,Nat.sub_self]
    exact ((A.top hi).mono (B.part A true i 0) Subset.rfl).join
      (B.connected A true hi (by omega)) (A.conn hi)
  rw [stack,ite_eq_right h]
  exact B.slab_conn A hi hr

lemma stack_dis (hi : i < 2*q) (hj : j < 2*q) (hr : r ≤ 4*p+1) (hu : u ≤ 4*p+1)
    (ne : i ≠ j ∨ r ≠ u) : Disjoint (B.stack A i r) (B.stack A j u) := by
  have dis := B.slab_dis A hi hj hr hu ne
  have left := (B.slab_off A hi hr).symm.mono_right (A.sub hj)
  have right := (B.slab_off A hj hu).mono_left (A.sub hi)
  unfold stack
  split_ifs
  · have cross := A.dis hi hj (by omega)
    simp [dis,left,right,cross]
  · exact Set.disjoint_union_left.mpr ⟨dis,right⟩
  · exact Set.disjoint_union_right.mpr ⟨dis,left⟩
  exact dis

def pairGrid : Bend.PairGrid G p q where
  cell := B.stack A
  conn _ _ hi hr := B.stack_conn A hi hr
  dis _ _ _ _ hi hj hr hu ne := B.stack_dis A hi hj hr hu ne
  horiz _ _ hi hr := (B.slab_hor A hi hr).mono (B.slab_sub A _ _) (B.slab_sub A _ _)
  vert _ _ hi hr ne :=
    (B.slab_vert A hi hr ne).mono (B.slab_sub A _ _) (B.slab_sub A _ _)
  down _ hi := (A.odd hi).symm.mono (B.thread_sub A _) (B.bot_sub A _)
  up _ hi := (A.even hi).mono (B.bot_sub A _) (B.thread_sub A _)

/-- A sequence of swapped windows is a clique certificate. -/
theorem clique (S : Sequence G D B.front w q) (wide : Bend.PairGrid.needed p ≤ q) :
    Problem.Minor (completeGraph (Fin p)) G :=
  (B.pairGrid S.links).clique wide

#print axioms slab
#print axioms slab_conn
#print axioms slab_off
#print axioms slab_dis
#print axioms slab_vert
#print axioms slab_hor
#print axioms stack
#print axioms slab_sub
#print axioms thread_sub
#print axioms bot_sub
#print axioms stack_conn
#print axioms stack_dis
#print axioms pairGrid
#print axioms clique
end GNRS.Strip.Banks
