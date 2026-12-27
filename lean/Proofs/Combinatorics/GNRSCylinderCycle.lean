import Proofs.Combinatorics.GNRSCylinderWheel

/-!
# Extracting a simple cycle from every row of a cylindrical minor

One actual edge is chosen across every seam. The two ends within
a cell can coincide, in which case its simple path can be a
singleton. Any choice of one point per block retains the column
order in the full rim.
-/

noncomputable section
open scoped Classical
namespace GNRS.Flat
open SimpleGraph Disc Set List

variable {V : Type*} {n p d : ℕ} {G H : SimpleGraph V} {D K S C : Set V}
  {f : Fin p → V} {x y z : V} {i j k : Fin n} {r s : ℕ}

namespace Wheel
variable (W : Wheel H n)

lemma before (h : i < j) (hx : x ∈ W.block i) (hy : y ∈ W.block j) : [x,y] <+ W.rim := by
  have pair : [i,j] <+ finRange n := by
    have lt : (⟨i.val,by simp⟩ : Fin (finRange n).length) < ⟨j.val,by simp⟩ :=
      Fin.mk_lt_mk.mpr h
    simpa using (Ear.pair_indices (List.pairwise_lt_finRange n |>.imp (fun h => ne_of_lt h))).mpr lt
  have c := pair.flatMap W.block
  rw [List.flatMap_cons,List.flatMap_cons,List.flatMap_nil,List.append_nil] at c
  exact (List.Sublist.append (List.singleton_sublist.mpr hx) (List.singleton_sublist.mpr hy)).trans c

lemma index (g : Fin n → V) (h : ∀ j, g j ∈ W.block j) :
    ∃ u : Fin n → Fin W.rim.length, StrictMono u ∧ ∀ j, W.rim.get (u j) = g j := by
  choose u e using fun j => List.mem_iff_get.mp (W.listed.mpr ⟨_,h j⟩)
  refine ⟨u,?_,e⟩
  intro i j lt
  rw [← Ear.pair_indices W.neat,e,e]
  exact W.before lt (h i) (h j)

end Wheel

namespace Drum

variable (M : Drum H K f n d)

/-- A wheel visiting each branch of one row once and in order. -/
def Traces (M : Drum H K f n d) (r : ℕ) (W : Wheel H n) : Prop :=
  ∀ j, nodes (W.block j) ⊆ M.cell r j

theorem trace (wide : 4 ≤ n) (hr : r < d) : ∃ W, M.Traces r W := by
  have next (i : Fin n) : ∃ j, Boundary.Next i j := by
    obtain ⟨_,j,_,_,h,_⟩ := Boundary.consecutive wide i
    exact ⟨j,h⟩
  have prev (j : Fin n) : ∃ i, Boundary.Next i j := by
    obtain ⟨i,_,_,h,_⟩ := Boundary.consecutive wide j
    exact ⟨i,h⟩
  choose u a using next
  choose v b using prev
  choose t l y m e using fun i => M.across r hr i _ (a i)
  have rt (j) : u (v j) = j := Boundary.next_unique (a _) (b j)
  have mem (j) : y (v j) ∈ M.cell r j := by
    simpa only [rt] using m (v j)
  choose block line sub using fun j =>
    (Via.along (M.conn r hr j) Subset.rfl (mem j) (l j)).line
  have edge (i j) (h : Boundary.Next i j) : H.Adj (t i) (y (v j)) := by
    rw [Boundary.prev_unique (b j) h]
    exact e i
  exact ⟨⟨wide,y ∘ v,t,block,line,edge,fun i j ne =>
    (M.sep _ hr _ hr i j (.inr ne)).mono (sub i) (sub j)⟩,sub⟩

variable {M} {W U : Wheel H n}

lemma Traces.locate (w : M.Traces r W) (xw : x ∈ W.rim) : ∃ i, x ∈ M.cell r i := by
  obtain ⟨i,h⟩ := W.listed.mp xw
  exact ⟨i,w i h⟩

lemma Traces.inside (w : M.Traces r W) (hr : r < d) : nodes W.rim ⊆ K := by
  intro x hx
  obtain ⟨j,h⟩ := w.locate hx
  exact M.inside r hr j h

lemma Traces.disjoint (w : M.Traces r W) (u : M.Traces s U) (hr : r < d) (hs : s < d)
    (ne : r ≠ s) : Disjoint (nodes W.rim) (nodes U.rim) := by
  apply Set.disjoint_left.mpr
  intro x a b
  obtain ⟨i,h⟩ := w.locate a
  obtain ⟨j,k⟩ := u.locate b
  exact Set.disjoint_left.mp (M.sep r hr s hs i j (.inl ne)) h k


#print axioms Traces
#print axioms trace
#print axioms Traces.locate
#print axioms Traces.inside
#print axioms Traces.disjoint

end Drum
#print axioms Wheel.before
#print axioms Wheel.index
end GNRS.Flat
