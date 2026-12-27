import Proofs.Combinatorics.GNRSTightCuts
import Proofs.Combinatorics.GNRSProblem

/-!
# Replacing weighted edges by tight edges

For the reduction preceding `eq:goal` of `Papers/gnrs-article.tex`
(§1 of `Research/GNRSChangingLengths.md`), start from an arbitrary
contraction on a positively weighted connected graph. A rank assignment
provides a convenient graph of subdivision, with no relationship to the
actual lengths. On this graph assign a new height extending the given
one and take all lengths to be its absolute increments. Every original
edge becomes a path of exactly its original length.
-/

noncomputable section
namespace GNRS.Trace
open SimpleGraph Problem

variable {V : Type*} {G : SimpleGraph V}

/-- Data of the prescribed-height problem before requiring tightness. -/
structure WeightedHeight (G : SimpleGraph V) where
  connected : G.Connected
  len : V → V → ℝ
  lengths : Lengths G len
  h : V → ℝ
  contraction : ∀ v w, |h v - h w| ≤ distance G len v w

namespace WeightedHeight
variable (A : WeightedHeight G) {v w : V}

/-- Split precisely those edges where the original height fails to
exhaust the available length. -/
def loose (v w : V) := |A.h w - A.h v| < A.len v w

/-- The unique apex above both endpoints with the specified sum of
the two half lengths. -/
def apex (v w : V) := (A.len v w + A.h v + A.h w) / 2

lemma above (h : A.loose v w) : A.h v < A.apex v w ∧ A.h w < A.apex v w := by
  obtain ⟨h₁, h₂⟩ := abs_lt.mp h
  unfold apex
  constructor <;> linarith only [h₁, h₂]

lemma apex_sum (v w : V) :
    (A.apex v w - A.h v) + (A.apex v w - A.h w) = A.len v w := by
  unfold apex
  ring

variable [Fintype V]

/-- An auxiliary injective height, used only to index points. -/
def rank (v : V) : ℝ := ((Fintype.equivFin V v).val : ℝ)

lemma rank_injective : Function.Injective (rank (V := V)) := by
  intro x y hxy
  apply (Fintype.equivFin V).injective
  apply Fin.ext
  unfold rank at hxy
  exact_mod_cast hxy

/-- Any nonempty connected finite graph admits an auxiliary tight
realization. The eventual height and lengths do not use these ranks. -/
def chart : Tight G where
  connected := A.connected
  h := rank
  len v w := |rank w - rank v|
  pos _ _ e := abs_pos.mpr (sub_ne_zero.mpr (rank_injective.ne e.ne.symm))
  tight _ _ _ := rfl

lemma unsplit (e : G.Adj v w) (h : ¬A.loose v w) : |A.h w - A.h v| = A.len v w := by
  have hc := (A.contraction v w).trans (A.lengths.dist_le_edge A.connected e)
  rw [abs_sub_comm] at hc
  exact le_antisymm hc (not_lt.mp h)

variable (T : Tight G)

/-- New height on the marked vertices, defined by the old endpoints
of the underlying edge. -/
def raised (x : T.cutMesh A.loose) : ℝ :=
  match x.val with
  | .vertex v => A.h v
  | .inside v w _ _ _ _ => A.apex v w

/-- Every length is reassigned from this height, including the lengths
of edges that were not split. -/
def adjusted (x y : T.cutMesh A.loose) : ℝ := |A.raised T y - A.raised T x|

lemma adjusted_symm (x y : T.cutMesh A.loose) :
    A.adjusted T x y = A.adjusted T y x := abs_sub_comm _ _

lemma adjusted_whole (e : G.Adj v w) (h : ¬A.loose v w) :
    A.adjusted T (T.cutVertex A.loose v) (T.cutVertex A.loose w) = A.len v w :=
  A.unsplit e h

lemma adjusted_left (e : G.Adj v w) (up : T.h v < T.h w) (h : A.loose v w) :
    A.adjusted T (T.cutVertex A.loose v) (T.cutMid A.loose e up h) =
      A.apex v w - A.h v :=
  abs_of_pos (sub_pos.mpr (A.above h).1)

lemma adjusted_right (e : G.Adj v w) (up : T.h v < T.h w) (h : A.loose v w) :
    A.adjusted T (T.cutMid A.loose e up h) (T.cutVertex A.loose w) =
      A.apex v w - A.h w := by
  rw [A.adjusted_symm T]
  exact abs_of_pos (sub_pos.mpr (A.above h).2)

lemma adjusted_pos {x y : T.cutMesh A.loose}
    (e : (T.subdivision (T.cutMesh A.loose)).Adj x y) : 0 < A.adjusted T x y := by
  have hp : ∀ a b, T.Gap (T.cutMesh A.loose) a b → 0 < A.adjusted T a b := by
    intro a b g
    refine T.cut_gap A.loose (P := fun s t => 0 < A.adjusted T s t) ?_ ?_ g
    · intro v w e _ h
      rw [A.adjusted_whole T e h]
      exact A.lengths.pos _ _ e
    · intro v w e up h
      rw [A.adjusted_left T e up h, A.adjusted_right T e up h]
      exact ⟨sub_pos.mpr (A.above h).1, sub_pos.mpr (A.above h).2⟩
  rcases e with h | h <;> obtain ⟨g⟩ := h
  · exact hp _ _ g
  · rw [A.adjusted_symm]
    exact hp _ _ g

/-- The tightened version is a literal graph subdivision. -/
def tightened : Tight (T.subdivision (T.cutMesh A.loose)) where
  connected := T.sub_connected _ (T.cut_mem _)
  h := A.raised T
  len := A.adjusted T
  pos := fun _ _ e => A.adjusted_pos T e
  tight := fun _ _ _ => rfl

lemma adjusted_lengths : Lengths (T.subdivision (T.cutMesh A.loose)) (A.adjusted T) :=
  ⟨fun _ _ e => A.adjusted_pos T e, fun x y _ => A.adjusted_symm T x y⟩

lemma height_preserved (v : V) : (A.tightened T).h (T.cutVertex A.loose v) = A.h v := rfl

#print axioms above
#print axioms apex_sum
#print axioms rank_injective
#print axioms chart
#print axioms unsplit
#print axioms adjusted_symm
#print axioms adjusted_whole
#print axioms adjusted_left
#print axioms adjusted_right
#print axioms adjusted_pos
#print axioms tightened
#print axioms adjusted_lengths
#print axioms height_preserved

end WeightedHeight
end GNRS.Trace
