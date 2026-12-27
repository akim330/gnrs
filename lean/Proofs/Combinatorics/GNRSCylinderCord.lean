import Proofs.Combinatorics.GNRSCylinderNested
import Proofs.Combinatorics.GNRSCylinderChannel
import Proofs.Combinatorics.GNRSDepthStrands

/-!
# A simple radial connection between adjacent cyclic rows

Join the two contacts within their column, retaining the portion
from the last visit of the first rim to the first visit of the
second. The two ends of the new path still belong to the designated
blocks, and its interior is disjoint from both rims.
-/

noncomputable section
open scoped Classical
namespace GNRS.Flat
open SimpleGraph Disc Set List

variable {V : Type*} {n p d : ℕ} {G H : SimpleGraph V} {D K S C A B T : Set V}
  {f : Fin p → V} {x y z a b c : V} {i j k : Fin n} {r s : ℕ}

namespace Drum

variable {M : Drum H K f n d} {W U : Wheel H n} {t : ℕ}
variable {L O : List V} {Q : Wheel H n}
/-- Radial step from row r to row r+1 in column j. -/
structure Cord (M : Drum H K f n d) (W U : Wheel H n) (r : ℕ) (j : Fin n)
    (x y : V) (L : List V) : Prop where
  first : x ∈ W.block j
  last : y ∈ U.block j
  path : Line H x y (Depth.segment x L y)
  inside : nodes L ⊆ M.cell r j ∪ M.cell (r+1) j
  away : Disjoint (nodes L) (nodes W.rim)
  clear : Disjoint (nodes L) (nodes U.rim)

theorem Traces.cord (w : M.Traces r W) (u : M.Traces (r+1) U) (hd : r+1 < d) (j : Fin n) :
    ∃ x y L, M.Cord W U r j x y L := by
  have h : r < d := by omega
  have dis := w.disjoint u h hd (by omega)
  have conn := (M.along _ hd j).join (M.conn _ h j) (M.conn _ hd j)
  have a := (W.line j).start
  have b := (U.line j).start
  let R := nodes W.rim ∪ nodes U.rim
  obtain ⟨x,⟨b₁,hx⟩,y,⟨b₂,hy⟩,p⟩ := transition (R := R) conn
    ⟨.inl (w j a),W.sub j a⟩ ⟨.inr (u j b),U.sub j b⟩ dis inter_subset_right
  have ne : y ≠ x := fun eq => Set.disjoint_left.mp dis hx (eq ▸ hy)
  obtain ⟨L,l,s⟩ := Round.route ne p
  have e := M.apart h hd (by omega)
  exact ⟨x,y,L,w.meets h (b₁.resolve_right (fun m => Set.disjoint_left.mp e
      (w.on_level hx) (M.on_level _ _ m))) hx,
    u.meets hd (b₂.resolve_left (fun m => Set.disjoint_left.mp e
      (M.on_level _ _ m) (u.on_level hy))) hy,
    l,s.trans sdiff_subset,Set.disjoint_left.mpr (fun _ m i => (s m).2 (.inl i)),
    Set.disjoint_left.mpr (fun _ m i => (s m).2 (.inr i))⟩

namespace Cord

variable (l : M.Cord W U r i x y L)
include l

lemma free (q : M.Traces s Q) (hd : r+1 < d) (hs : s < d)
    (ne : s ≠ r) (off : s ≠ r+1) : Disjoint (nodes L) (nodes Q.rim) := by
  have e := (M.apart (by omega : r < d) hs ne.symm).mono (M.on_level r i) q.on_level
  have g := (M.apart hd hs off.symm).mono (M.on_level _ i) q.on_level
  exact (Set.disjoint_union_left.mpr ⟨e,g⟩).mono_left l.inside

lemma localize (m : z ∈ nodes L) : ∃ s, r ≤ s ∧ s ≤ r+1 ∧ z ∈ M.cell s i := by
  rcases l.inside m with h|h
  · exact ⟨r,le_rfl,by omega,h⟩
  exact ⟨r+1,by omega,le_rfl,h⟩

lemma separate {P : Wheel H n} (o : M.Cord P Q s j a b O) (hd : r+1 < d) (hs : s+1 < d)
    (part : r+1 < s ∨ s+1 < r ∨ i ≠ j) : Disjoint (nodes L) (nodes O) := by
  apply Set.disjoint_left.mpr
  intro z m n
  obtain ⟨u,p,t,v⟩ := l.localize m
  obtain ⟨w,r,s,y⟩ := o.localize n
  exact Set.disjoint_left.mp (M.sep u (by omega) w (by omega) i j (by omega)) v y


#print axioms free
#print axioms localize
#print axioms separate

end Cord
#print axioms Cord
#print axioms Traces.cord
end Drum
end GNRS.Flat
