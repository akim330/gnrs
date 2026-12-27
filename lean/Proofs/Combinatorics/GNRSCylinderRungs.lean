import Proofs.Combinatorics.GNRSCylinderCord

/-!
# Radial steps across successive intervals are disjoint

Within a column, adjacent steps may both use vertices of their
shared row's branch set. The circuit in that row separates their
interiors. This supplies actual paths in place of formal branches,
even in cells with no prescribed internal crossing.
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
open Round

variable [Fintype V] {D₀ : Column.Rotation H} {σ : ℤ}

lemma AtSide.stem {P : List V} {I : Indexing D₀ P}
    (path : Line H x y (Depth.segment x L y)) (a : AtSide I A σ) (hx : x ∈ A)
    (off : Disjoint (nodes L) (nodes P)) : AtSide I (nodes L) σ := by
  have chain : ((x :: L) ++ [y]).IsChain H.Adj := path.chain
  have c := chain_connected chain.left_of_append (by simp)
  rw [nodes_cons] at c
  have dis : Disjoint (insert x (nodes L)) (nodes P) :=
    Set.disjoint_insert_left.mpr ⟨(a x hx).1,off⟩
  exact (a.same c dis ⟨x,.inl rfl,hx⟩).smaller (Set.subset_insert ..)

namespace Cord

variable (l : M.Cord W U r i x y L)
include l

lemma from_below (I : Indexing D₀ U.rim) (w : M.Traces r W)
    (u : AtSide I (M.level r) σ) : AtSide I (nodes L) σ :=
  AtSide.stem l.path u (M.on_level _ _ (w _ l.first)) l.clear

lemma from_above (I : Indexing D₀ W.rim) (u : M.Traces (r+1) U)
    (v : AtSide I (M.level (r+1)) σ) : AtSide I (nodes L) σ := by
  have path := l.path.reverse
  rw [Depth.Strip.reverse] at path
  rw [← nodes_reverse (L := L)]
  exact AtSide.stem path v (M.on_level _ _ (u _ l.last)) (by rw [nodes_reverse]; exact l.away)

theorem consecutive (D : Column.Rotation H) (w : M.Traces r W) (u : M.Traces (r+1) U)
    (q : M.Traces (r+1+1) Q) (hd : r+1+1 < d) (o : M.Cord U Q (r+1) j a b O) :
    Disjoint (nodes L) (nodes O) := by
  let I := U.circuit.labeling D
  obtain ⟨σ,sign,s,t⟩ := u.nested I (by omega) hd
  have h := l.from_below I w (s r (by omega))
  have k := o.from_above I q (t _ (by omega) hd)
  apply Set.disjoint_left.mpr
  intro z m n
  have e := (h z m).2.symm.trans (k z n).2
  omega

end Cord

/-- Specify all wheels and paths of a channel as witnesses in
the corresponding grid branches. -/
structure Follows (M : Drum H K f n d) (q : ℕ) (U : Channel H n q) : Prop where
  room : q+1 ≤ d
  trace : ∀ r ≤ q, M.Traces r (U.wheel r)
  link : ∀ r < q, ∀ j, M.Cord (U.wheel r) (U.wheel (r+1)) r j
    (U.start r j) (U.stop r j) (U.mid r j)


#print axioms AtSide.stem
#print axioms Cord.from_below
#print axioms Cord.from_above
#print axioms Cord.consecutive
#print axioms Follows

end Drum
end GNRS.Flat
