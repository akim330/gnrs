import Proofs.Combinatorics.GNRSStripWiden
import Mathlib.Data.Finset.Sort

/-!
# Extracting many disjoint crossings from an ordered belt

The two exterior grids are successive rows immediately above and
below the central row of the mesh. A window may use all of its
second buffer to realize the two crossed connections. The second
buffers then guarantee that their supports are pairwise disjoint.
-/

noncomputable section
namespace GNRS.Strip.Belt
open SimpleGraph Flat Disc Set

variable {V : Type*} {G : SimpleGraph V} {p w h n k q : ℕ}
    {S Z : Set V} (M : Belt G S p w h k) (U : Blocks w n)

/-- A pair of outward distances on the two sides of the seam. -/
def level (k : ℕ) (s : Bool) (r : ℕ) := if s then k-(r+1) else k+1+r

include M in
lemma level_ok (s : Bool) {r : ℕ} (hr : r ≤ 2*p) : level k s r < h ∧ level k s r ≠ k := by
  have up := M.above
  have dn := M.below
  unfold level
  split <;> omega

def banks : Banks G S p w where
  cell s r x := M.cell x (level k s r)
  conn s _ _ hr hx := M.conn hx (M.level_ok s hr).1
  off s _ _ hr hx := M.outside hx (M.level_ok s hr).1 (M.level_ok s hr).2
  dis s t r u x y hr hu hx hy ne := by
    refine M.dis hx (M.level_ok s hr).1 hy (M.level_ok t hu).1 ?_
    have up := M.above
    cases s <;> cases t <;> simp [level] at ne ⊢ <;> omega
  hor s _ _ hr hx := M.hor hx (M.level_ok s hr).1
  ver s r x hr hx := by
    cases s
    · exact M.ver hx (M.level_ok false hr).1
    have up := M.above
    have eq : level k true r = level k true (r+1)+1 := by simp [level]; omega
    rw [eq]
    exact (M.ver hx (eq ▸ (M.level_ok true hr.le).1)).symm

/-- The second-buffer columns are available at each end for the
two spare bars. -/
abbrev Crossed (Z : Set V) (i : Fin n) :=
  Swap G (available G S Z (M.layers U) i) (M.banks.front true) (M.banks.front false)
    (U.left i - 2) (U.right i + 2)

/-- The window survives all jump tests and cannot support a
crossing with the prescribed four exterior contacts. -/
structure Quiet (Z : Set V) (i : Fin n) : Prop where
  clean : (M.layers U).Clean G Z i
  no : ¬ Nonempty (M.Crossed U Z i)

/-- Strictly increasing choice of a prescribed number of indices
outside a finite deleted set, retaining the original column order. -/
lemma skip (E : Finset (Fin n)) (many : E.card+q ≤ n) :
    ∃ f : Fin q → Fin n, StrictMono f ∧ ∀ i, f i ∉ E := by
  let A := Finset.univ \ E
  have size : q ≤ A.card := by
    simp only [A,Finset.card_sdiff_of_subset (Finset.subset_univ E),
      Finset.card_univ,Fintype.card_fin]
    omega
  obtain ⟨B,sub,eq⟩ := Finset.exists_subset_card_eq size
  exact ⟨_,(B.orderEmbOfFin eq).strictMono,
    fun i => (Finset.mem_sdiff.mp (sub (B.orderEmbOfFin_mem eq i))).2⟩

/-- After reindexing the surviving windows, the domain lemma
supplies the full disjointness assertion on central supports. -/
theorem quiet (excluded : ¬ Problem.Minor (completeGraph (Fin p)) G)
    (E : Finset (Fin n)) (many : E.card+Bend.PairGrid.needed p ≤ n)
    (survive : ∀ i ∉ E, (M.layers U).Clean G Z i) :
    ∃ i ∉ E, M.Quiet U Z i := by
  obtain ⟨f,mono,out⟩ := skip E many
  by_contra bad
  have exists_swap (i : Fin (Bend.PairGrid.needed p)) : Nonempty (M.Crossed U Z (f i)) :=
    by_contra fun h => bad ⟨f i,out i,survive _ (out i),h⟩
  let seq : Sequence G S M.banks.front w (Bend.PairGrid.needed p) :=
    { left := fun i => U.left (f i)-2
      right := fun i => U.right (f i)+2
      zone := fun i => available G S Z (M.layers U) (f i)
      bounded := fun i => by have := U.stop (f i); omega
      sorted := fun _ _ h => by have := U.gap (mono h); omega
      sub := fun i => available_sub _ _ _ _ _
      dis := fun i _ ne => available_disjoint (survive _ (out i)) (mono.injective.ne ne)
      swap := fun i => Classical.choice (exists_swap i) }
  exact excluded (M.banks.clique seq le_rfl)

#print axioms level
#print axioms level_ok
#print axioms banks
#print axioms Crossed
#print axioms Quiet
#print axioms skip
#print axioms quiet
end GNRS.Strip.Belt
