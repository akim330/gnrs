import Proofs.Combinatorics.GNRSStripArcList

/-!
# Central marked row of the mesh

Partition the entire active perimeter into upper and lower blocks.
The blocks on both banks are indexed from left to right, independent
of their orientations in the ambient perimeter. A central cell
consists of these two blocks and the actual transaction bar between
their pins. The column order on the local disk is always increasing
on the upper bank and decreasing on the lower bank.
-/

noncomputable section
namespace GNRS.Strip
open SimpleGraph Disc Set List

variable {V : Type*} {G : SimpleGraph V} {S R : Set V} {p w h k : ℕ}
    {M : Belt G S p w h k} {s t : Bool} {l i j r : ℕ} {x : V}

/-- Geometry of the marked transaction, relative to the central
row of the mesh. R is the union of active rims. -/
structure Marks (M : Belt G S p w h k) (R : Set V) where
  block : Bool → ℕ → List V
  pin : Bool → ℕ → V
  bar : ℕ → List V
  point : ∀ s ⦃i⦄, i < w → pin s i ∈ block s i
  nd : ∀ s ⦃i⦄, i < w → (block s i).Nodup
  chain : ∀ s ⦃i⦄, i < w → (block s i).IsChain G.Adj
  pins : ∀ ⦃i⦄, i < w → Line G (pin true i) (pin false i) (bar i)
  dis : ∀ ⦃i⦄, i < w → Disjoint (nodes (block true i)) (nodes (block false i))
  cover : ∀ ⦃i⦄, i < w → M.cell i k =
    nodes (block true i) ∪ nodes (block false i) ∪ nodes (bar i)
  meet : ∀ ⦃i⦄, i < w → M.cell i k ∩ R = nodes (block true i) ∪ nodes (block false i)
  full : ∀ x ∈ R, ∃ i < w, x ∈ M.cell i k
  trim : ∀ ⦃i⦄, i < w → ∀ x ∈ bar i, x ∈ R → x = pin true i ∨ x = pin false i
  hor : ∀ s ⦃i⦄, i+1 < w → Touch G (nodes (block s i)) (nodes (block s (i+1)))
  ver : ∀ s ⦃i⦄, i < w → Touch G (M.banks.front s i) (nodes (block s i))

namespace Marks
variable (m : Marks M R)
lemma cell_off (hi : i < w) (hj : j < w) (ne : i ≠ j) :
    Disjoint (M.cell i k) (M.cell j k) := by
  have kh : k < h := by have := M.below; omega
  exact M.dis hi kh hj kh (.inl ne)

lemma side (s : Bool) (hi : i < w) : nodes (m.block s i) ⊆ M.cell i k := by
  rw [m.cover hi]
  cases s
  · exact fun _ h => .inl (.inr h)
  exact fun _ h => .inl (.inl h)

lemma old (s : Bool) (hi : i < w) : nodes (m.block s i) ⊆ R := by
  intro x mem
  have both : x ∈ M.cell i k ∩ R := by
    rw [m.meet hi]
    cases s
    · exact .inr mem
    exact .inl mem
  exact both.2

lemma sub (hi : i < w) : nodes (m.bar i) ⊆ M.cell i k := by
  rw [m.cover hi]
  exact subset_union_right

lemma pin_mem (s : Bool) (hi : i < w) : m.pin s i ∈ M.cell i k :=
  m.side s hi (m.point s hi)

lemma bar_dis (hi : i < w) (hj : j < w) (ne : i ≠ j) :
    Disjoint (nodes (m.bar i)) (nodes (m.bar j)) :=
  (cell_off (M := M) hi hj ne).mono (m.sub hi) (m.sub hj)

lemma pin_ne (hi : i < w) : m.pin true i ≠ m.pin false i :=
  fun eq => Set.disjoint_left.mp (m.dis hi) (eq ▸ m.point true hi) (m.point false hi)

def rim (l r : ℕ) := arc (m.block true) l r ++ (arc (m.block false) l r).reverse

lemma block_dis (hi : i < w) (hj : j < w) (ne : s ≠ t ∨ i ≠ j) :
    Disjoint (nodes (m.block s i)) (nodes (m.block t j)) := by
  by_cases h : i = j
  · subst j
    cases s <;> cases t
    · simp at ne
    · exact (m.dis hi).symm
    · exact m.dis hi
    simp at ne
  exact (cell_off (M := M) hi hj h).mono (m.side _ hi) (m.side _ hj)

lemma arc_nd (s : Bool) (hr : r ≤ w) : (arc (m.block s) l r).Nodup :=
  arc_neat (fun _ _ a => m.nd s (lt_of_lt_of_le a hr))
    (fun _ _ _ h b => m.block_dis (by omega) (by omega) (.inr h.ne))

lemma rim_nd (l) (hr : r ≤ w) : (m.rim l r).Nodup := by
  refine List.nodup_append'.mpr ⟨m.arc_nd _ hr,List.nodup_reverse.mpr (m.arc_nd _ hr),?_⟩
  intro x a b
  obtain ⟨i,_,hi,mi⟩ := arc_mem.mp a
  obtain ⟨j,_,hj,mj⟩ := arc_mem.mp (List.mem_reverse.mp b)
  exact Set.disjoint_left.mp (m.block_dis (s := true) (t := false)
    (i := i) (j := j) (by omega) (by omega) (.inl (by decide))) mi mj

lemma mem_rim (hr : r ≤ w) : x ∈ m.rim l r ↔ x ∈ R ∧ ∃ j, l ≤ j ∧ j < r ∧ x ∈ M.cell j k := by
  simp only [rim,List.mem_append,List.mem_reverse,arc_mem]
  constructor
  · rintro (⟨j,a,b,mj⟩|⟨j,a,b,mj⟩)
    · exact ⟨m.old true (i := j) (by omega) mj,j,a,b,m.side true (by omega) mj⟩
    exact ⟨m.old false (i := j) (by omega) mj,j,a,b,m.side false (by omega) mj⟩
  rintro ⟨old,j,a,b,hj⟩
  have t : x ∈ M.cell j k ∩ R := ⟨hj,old⟩
  rw [m.meet (show j < w by omega)] at t
  exact t.imp (fun z => ⟨j,a,b,z⟩) (fun z => ⟨j,a,b,z⟩)

end Marks

#print axioms Marks
#print axioms Marks.cell_off
#print axioms Marks.side
#print axioms Marks.old
#print axioms Marks.sub
#print axioms Marks.pin_mem
#print axioms Marks.bar_dis
#print axioms Marks.pin_ne
#print axioms Marks.rim
#print axioms Marks.block_dis
#print axioms Marks.arc_nd
#print axioms Marks.rim_nd
#print axioms Marks.mem_rim
end GNRS.Strip
