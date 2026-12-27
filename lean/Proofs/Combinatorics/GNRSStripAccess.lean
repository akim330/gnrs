import Proofs.Combinatorics.GNRSStripPads

/-!
# Access to the two outer grids through the marked cells

The permitted support consists of the window domain and all
second-buffer marks in the society. Ordinary rail cells lie on
the active rim and the spare bars use the two extreme columns
outside the domain. Thus every rail cell avoids its interior.
-/

noncomputable section
namespace GNRS.Strip
open SimpleGraph Disc Set List

variable {V : Type*} {G : SimpleGraph V} {S R Z J D : Set V} {p w h k n r l : ℕ}
  {M : Belt G S p w h k} {q : ℕ} {i : Fin q} {U : Blocks w q}

namespace Marks
variable (m : Marks M R)

lemma pad_off (room : l+n+1 < w) (rim : Disjoint J R)
    (left : Disjoint J (M.cell l k)) (right : Disjoint J (M.cell (l+n+1) k))
    (hr : r ≤ 2*n+2) : Disjoint J (m.pad l n r) := by
  have bound := lt_of_le_of_lt (col_bounds l n r).2 room
  unfold pad
  split_ifs
  · exact rim.mono_right (m.old _ bound)
  · exact rim.mono_right (m.old _ bound)
  have either : column l n r = l ∨ column l n r = l+n+1 := by
    unfold column
    split <;> omega
  rcases either with e|e
  · rwa [e]
  rwa [e]

/-- The two copies of the same spare bar close the rail. Its
contacts lie in the actual upper and lower outside grids. -/
def access (room : l+n+1 < w) (rim : Disjoint J R)
    (left : Disjoint J (M.cell l k)) (right : Disjoint J (M.cell (l+n+1) k))
    (survive : ∀ x, l ≤ x → x ≤ l+n+1 → M.cell x k ⊆ D) (sub : J ⊆ D) :
    Access G J D (m.gate l n) (M.banks.front true) (M.banks.front false) l (l+n+1) where
  toRanks := ranks n
  cell := m.pad l n
  inside := sub
  sub r _ := (m.pad_in room r).trans (survive _ (col_bounds l n r).1 (col_bounds l n r).2)
  conn r _ := m.pad_conn room r
  dis _ _ hr ht ne a b := m.pad_dis room hr ht ne a b
  touch _ hr := m.pad_touch room hr
  gate := m.pad_gate room
  avoidJ _ hr := m.pad_off room rim left right hr
  close := m.pad_close _ _
  col := column l n
  bound r _ := col_bounds l n r
  inc _ _ st hi := col_up l st hi
  dec _ _ lo st hi := col_down l lo st hi
  upper r hr := (m.ver true (lt_of_le_of_lt (col_bounds l n r).2 room)).mono
    Subset.rfl (m.pad_upper room hr)
  lower r hr _ := (m.ver false (lt_of_le_of_lt (col_bounds l n r).2 room)).mono
    Subset.rfl (m.pad_lower room hr)

end Marks

namespace Blocks

def base (U : Blocks w q) (i : Fin q) := U.left i - 2
def count (U : Blocks w q) (i : Fin q) := U.right i - U.left i + 3

lemma first (U : Blocks w q) (i : Fin q) : U.base i+1 = U.left i-1 := by
  unfold base
  have := U.start i
  omega

lemma last (U : Blocks w q) (i : Fin q) : U.base i+U.count i+1 = U.right i+2 := by
  unfold base count
  have := U.start i
  have := U.ordered i
  omega

lemma space (U : Blocks w q) (i : Fin q) : U.base i+U.count i+1 < w := by
  rw [U.last]
  exact U.stop i

end Blocks

lemma Belt.spare (M : Belt G S p w h k) (U : Blocks w q) (i : Fin q)
    {x : ℕ} (which : x = U.left i - 2 ∨ x = U.right i+2) :
    Disjoint (M.area U i Z) (M.cell x k) := by
  have a := U.start i
  have b := U.stop i
  have c := U.ordered i
  have xx : x < w := by omega
  have kk : k < h := by have := M.below; omega
  apply Set.disjoint_left.mpr
  intro v u t
  obtain ⟨y,lo,hi,p⟩ := M.dom_mark U u (M.toMesh.marked xx kk t)
  have eq := (M.unique xx kk (by omega) kk t p).1
  omega

namespace Marks
variable (m : Marks M R)

/-- The interval of the active rim used in this window. -/
def edgeList (U : Blocks w q) (i : Fin q) :=
  m.rim (U.base i+1) (U.base i+U.count i+1)

/-- The actual list of test gates on both sides. -/
def gates (U : Blocks w q) (i : Fin q) := m.gate (U.base i) (U.count i)

lemma edge_eq (U : Blocks w q) (i : Fin q) :
    m.edgeList U i = m.rim (U.left i-1) (U.right i+1+1) := by
  rw [edgeList,U.first,U.last]

theorem corridor (U : Blocks w q) (i : Fin q) (Z : Set V) :
    Nonempty (Access G (M.area U i Z \ R) (available G S Z (M.layers U) i) (m.gates U i)
      (M.banks.front true) (M.banks.front false) (U.left i-2) (U.right i+2)) := by
  have off : Disjoint (M.area U i Z \ R) R := Set.disjoint_sdiff_left
  have left := (M.spare (Z := Z) U i (.inl (Eq.refl (U.left i-2)))).mono_left
    (sdiff_subset (t := R))
  have right := (M.spare (Z := Z) U i (.inr (U.last i))).mono_left (sdiff_subset (t := R))
  have pass (x) (lo : U.base i ≤ x) (hi : x ≤ U.base i+U.count i+1) :
      M.cell x k ⊆ available G S Z (M.layers U) i := by
    rw [U.last] at hi
    exact M.available_cell U i lo hi
  rw [← U.last i]
  exact ⟨m.access (U.space i) off left right pass (fun _ h => .inl h.1)⟩

end Marks
#print axioms Marks.pad_off
#print axioms Marks.access
#print axioms Blocks.base
#print axioms Blocks.count
#print axioms Blocks.first
#print axioms Blocks.last
#print axioms Blocks.space
#print axioms Belt.spare
#print axioms Marks.edgeList
#print axioms Marks.gates
#print axioms Marks.edge_eq
#print axioms Marks.corridor
end GNRS.Strip
