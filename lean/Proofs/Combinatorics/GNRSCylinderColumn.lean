import Proofs.Combinatorics.GNRSCylinderProtected
import Proofs.Combinatorics.GNRSChannelAnnulusBase

/-!
# Connected portions of a column between two circuits

Take whole blocks, with the interiors of the radial paths leaving
them. Thus the last set in an interval ends immediately before
the gate on the next row. This convention also works when both
paths at an intermediate layer have the same endpoint.
-/

noncomputable section
open scoped Classical
namespace GNRS.Flat
open SimpleGraph Disc Set Round Depth

variable {V : Type*} {n p d t a : ℕ} {G H P : SimpleGraph V} {D K S C Z R : Set V}
  {f : Fin p → V} {x y z : V} {i j k : Fin n} {r s : ℕ}
  {F : Set (List V)}

namespace Channel
variable {b q : ℕ} (U : Channel P n d)

/-- Row r in one column, up to but excluding the next gate. -/
def sectionAt (r : ℕ) (i : Fin n) :=
  nodes ((U.wheel r).block i) ∪ nodes (U.mid r i)

/-- A half-open interval of the column i. -/
def column (a b : ℕ) (i : Fin n) := {x | ∃ r, a ≤ r ∧ r < b ∧ x ∈ U.sectionAt r i}

/-- Include just one point of the final rim. -/
def privatePath (a b : ℕ) (i : Fin n) := insert (U.stop (b-1) i) (U.column a b i)

lemma stop_block (ha : 1 ≤ a) (ad : a ≤ d) (i : Fin n) :
    U.stop (a-1) i ∈ (U.wheel a).block i := by
  have e := U.last (a-1) (by omega) i
  rwa [Nat.sub_add_cancel ha] at e

lemma stop_rim (ha : 1 ≤ a) (ad : a ≤ d) (i : Fin n) :
    U.stop (a-1) i ∈ (U.wheel a).rim :=
  (U.wheel a).sub _ (U.stop_block ha ad i)

lemma section_conn (h : r < d) (i : Fin n) :
    (P.induce (U.sectionAt r i)).Connected := by
  have chain : ((U.start r i :: U.mid r i) ++ [U.stop r i]).IsChain P.Adj :=
    (U.path r h i).chain
  have c := chain_connected chain.left_of_append (by simp)
  rw [nodes_cons] at c
  have m : U.start r i ∈ nodes ((U.wheel r).block i) := U.first r h i
  have joined := induce_union_connected ((U.wheel r).line i).conn.preconnected
    c.preconnected ⟨_,m,.inl rfl⟩
  rw [Set.union_insert,insert_eq_of_mem (mem_union_left _ m)] at joined
  exact joined

/-- Even an empty middle list leaves a neighbor at the last
step, namely the initial vertex of the single-edge path. -/
lemma last_edge (h : r < d) (i : Fin n) :
    ∃ x ∈ U.sectionAt r i, P.Adj (U.stop r i) x := by
  have c := (U.path r h i).conn
  have entry := (U.path r h i).start
  have exit := (U.path r h i).finish
  have first : U.start r i ∈ U.sectionAt r i := .inl (U.first r h i)
  by_contra! bad
  have ne : U.start r i ≠ U.stop r i := by
    intro e
    have dis := U.apart _ h.le _ h (by omega)
    exact Set.disjoint_left.mp dis ((U.wheel r).sub i (U.first _ h i))
      (e.symm ▸ (U.wheel (r+1)).sub i (U.last _ h i))
  have : U.start r i = U.stop r i := by
    refine propagate (P := fun z => z = U.stop r i) c exit rfl ?_ entry
    intro y _ z hz e eq
    subst y
    simp only [mem_nodes,Depth.segment,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|m|t
    · exact (bad _ first e).elim
    · exact (bad _ (.inr m) e).elim
    exact t
  exact ne this

lemma add_row (h : a ≤ b) (i : Fin n) :
    U.column a (b+1) i = U.column a b i ∪ U.sectionAt b i := by
  ext x
  constructor
  · rintro ⟨r,l,t,m⟩
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp t) with lt|rfl
    · exact .inl ⟨r,l,lt,m⟩
    exact .inr m
  rintro (⟨r,l,t,m⟩|m)
  · exact ⟨r,l,by omega,m⟩
  exact ⟨b,h,by omega,m⟩

lemma enter (ab : a < b) (bd : b ≤ d) (i : Fin n) :
    ∃ x ∈ U.column a b i, P.Adj (U.stop (b-1) i) x := by
  obtain ⟨x,h,e⟩ := U.last_edge (show b-1 < d by omega) i
  exact ⟨x,⟨_,by omega,by omega,h⟩,e⟩

theorem column_conn (ab : a < b) (bd : b ≤ d) (i : Fin n) :
    (P.induce (U.column a b i)).Connected := by
  induction b,ab using Nat.le_induction with
  | base =>
    have emp : U.column a a i = ∅ := eq_empty_iff_forall_notMem.mpr (by
      rintro _ ⟨_,m,t,_⟩
      omega)
    rw [U.add_row le_rfl,emp,empty_union]
    exact U.section_conn bd _
  | succ b ab ih =>
    obtain ⟨x,m,e⟩ := U.enter ab (by omega) i
    rw [U.add_row (by omega)]
    exact connected_induce_union (ih (by omega)).preconnected (U.section_conn bd i).preconnected
      m (.inl (U.stop_block (by omega) (by omega) i)) e.symm

theorem private_conn (ab : a < b) (bd : b ≤ d) (i : Fin n) :
    (P.induce (U.privatePath a b i)).Connected := by
  obtain ⟨x,m,e⟩ := U.enter ab bd i
  exact insert_connected (U.column_conn ab bd i) m e

lemma column_rim (bd : b ≤ d) (i : Fin n) :
    Disjoint (U.column a b i) (nodes (U.wheel b).rim) := by
  apply Set.disjoint_left.mpr
  rintro x ⟨r,_,h,m|m⟩ l
  · exact Set.disjoint_left.mp (U.apart r (by omega) b bd h.ne) ((U.wheel r).sub _ m) l
  exact Set.disjoint_left.mp (U.clear r (by omega) i _ bd) m l

lemma columns (bd : b ≤ d) (ne : i ≠ j) :
    Disjoint (U.column a b i) (U.column a b j) := by
  apply Set.disjoint_left.mpr
  rintro x ⟨r,_,hr,m|m⟩ ⟨s,_,hs,v|v⟩
  · by_cases eq : r = s
    · subst s
      exact Set.disjoint_left.mp ((U.wheel r).apart _ _ ne) m v
    exact Set.disjoint_left.mp (U.apart r (by omega) s (by omega) eq)
      ((U.wheel r).sub i m) ((U.wheel s).sub j v)
  · exact Set.disjoint_left.mp (U.clear s (by omega) j r (by omega)) v ((U.wheel r).sub _ m)
  · exact Set.disjoint_left.mp (U.clear r (by omega) i s (by omega)) m ((U.wheel s).sub _ v)
  exact Set.disjoint_left.mp (U.disjoint r (by omega) s (by omega) i j (.inr ne)) m v

lemma private_dis (hb : 1 ≤ b) (bd : b ≤ d) (ne : i ≠ j) :
    Disjoint (U.privatePath a b i) (U.privatePath a b j) := by
  apply Set.disjoint_left.mpr
  rintro x (rfl|m) (e|v)
  · exact ne (U.inj hb bd e)
  · exact Set.disjoint_left.mp (U.column_rim bd _) v (U.stop_rim hb bd i)
  · subst x
    exact Set.disjoint_left.mp (U.column_rim bd _) m (U.stop_rim hb bd j)
  exact Set.disjoint_left.mp (U.columns bd ne) m v

#print axioms sectionAt
#print axioms column
#print axioms privatePath
#print axioms stop_block
#print axioms stop_rim
#print axioms section_conn
#print axioms last_edge
#print axioms add_row
#print axioms enter
#print axioms column_conn
#print axioms private_conn
#print axioms column_rim
#print axioms columns
#print axioms private_dis

end Channel
end GNRS.Flat
