import Proofs.Combinatorics.GNRSCylinderCycle

/-!
# Whole rows and their contacts with a circuit

A row is connected by virtue of its traced circuit. From a cell
in either adjacent row, walk towards the circuit through the
current column only. Keep the part before first contact. The
resulting set contains a vertex of the adjacent row, is disjoint
from the circuit and has a neighbor in the correct block.
-/

noncomputable section
open scoped Classical
namespace GNRS.Flat
open SimpleGraph Disc Set List

variable {V : Type*} {n p d : ℕ} {G H : SimpleGraph V} {D K S C A B T : Set V}
  {f : Fin p → V} {x y z a b c : V} {i j k : Fin n} {r s : ℕ}

namespace Drum

variable {M : Drum H K f n d} {W U : Wheel H n} {t : ℕ}

def level (M : Drum H K f n d) (r : ℕ) : Set V := {x | ∃ j, x ∈ M.cell r j}

lemma on_level (M : Drum H K f n d) (r : ℕ) (i : Fin n) : M.cell r i ⊆ M.level r :=
  fun _ m => ⟨_,m⟩

lemma apart (M : Drum H K f n d) (hr : r < d) (hs : s < d) (ne : r ≠ s) :
    Disjoint (M.level r) (M.level s) := by
  apply Set.disjoint_left.mpr
  rintro x ⟨j,m⟩ ⟨i,h⟩
  exact Set.disjoint_left.mp (M.sep r hr s hs j i (.inl ne)) m h

lemma Traces.on_level (w : M.Traces r W) : nodes W.rim ⊆ M.level r :=
  fun _ m => w.locate m

lemma row_conn (M : Drum H K f n d) (wide : 4 ≤ n) (hr : r < d) :
    (H.induce (M.level r)).Connected := by
  obtain ⟨P,w⟩ := M.trace wide hr
  have conn := P.circuit.connected
  obtain ⟨x,hx⟩ := Disc.inhabited conn
  apply Via.gather (w.on_level hx)
  rintro y ⟨j,hy⟩
  have start := (P.line j).start
  exact (Via.along conn w.on_level hx (P.sub j start)).trans
    (Via.along (M.conn _ hr j) (M.on_level _ j) (w j start) hy)

lemma Traces.meets (w : M.Traces r W) (hr : r < d)
    (u : x ∈ M.cell r j) (v : x ∈ W.rim) : x ∈ W.block j := by
  obtain ⟨l,h⟩ := W.listed.mp v
  have eq : l = j :=
    by_contra fun ne => Set.disjoint_left.mp (M.sep r hr r hr l j (.inr ne)) (w l h) u
  exact eq ▸ h

lemma consecutive (M : Drum H K f n d) (hr : r < d) (hs : s < d)
    (near : r+1 = s ∨ s+1 = r) (i : Fin n) :
    Touch H (M.cell r i) (M.cell s i) := by
  rcases near with rfl|rfl
  · exact M.along _ hs i
  exact (M.along _ hr i).symm

/-- One contact from the row s to the rim of r, using only the
two cells in column j. The set A omits every vertex of the rim. -/
structure Contact (M : Drum H K f n d) (W : Wheel H n) (r s : ℕ)
    (j : Fin n) (x : V) (A : Set V) : Prop where
  endpt : x ∈ W.block j
  sub : A ⊆ M.cell r j ∪ M.cell s j
  conn : (H.induce A).Connected
  off : Disjoint A (nodes W.rim)
  near : ∃ y ∈ A, H.Adj x y
  far : (A ∩ M.cell s j).Nonempty

theorem Traces.contact (w : M.Traces r W) (hr : r < d) (hs : s < d)
    (near : r+1 = s ∨ s+1 = r) (j : Fin n) :
    ∃ x A, M.Contact W r s j x A := by
  obtain ⟨x,hx⟩ := Disc.inhabited (M.conn _ hs j)
  let B := M.cell r j ∪ M.cell s j
  have conn := (M.consecutive hr hs near j).join (M.conn _ hr j) (M.conn _ hs j)
  have dis := (M.apart hr hs (by omega)).mono w.on_level (M.on_level s j)
  have b : x ∈ B \ nodes W.rim := ⟨.inr hx,fun n => Set.disjoint_left.mp dis n hx⟩
  have z := (W.line j).start
  obtain ⟨u,m,v,⟨a,c⟩,e⟩ := part_exit conn b
    ⟨_,.inl (w j z),W.sub j z⟩
  have l := a.resolve_right (Set.disjoint_left.mp dis c)
  have sub := part_sub H (B \ nodes W.rim) x
  exact ⟨v,_,w.meets hr l c,sub.trans sdiff_subset,part_connected H b,
    Set.disjoint_left.mpr (fun _ h => (sub h).2),⟨u,m,e.symm⟩,x,mem_part H b,hx⟩


#print axioms level
#print axioms on_level
#print axioms apart
#print axioms Traces.on_level
#print axioms row_conn
#print axioms Traces.meets
#print axioms consecutive
#print axioms Contact
#print axioms Traces.contact

end Drum
end GNRS.Flat
