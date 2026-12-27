import Proofs.Combinatorics.GNRSTightHeight

/-!
# The exact metric after tightening an arbitrary height

For the edge splitting before `eq:goal` of `Papers/gnrs-article.tex`,
expand each edge into the prescribed one or two pieces to get the upper
bound on distances. For the reverse bound extend the original distance
from one endpoint to the inserted vertices. Its increment on each new
edge is at most the reassigned length, so no new walk can be shorter.
-/

noncomputable section
namespace GNRS.Trace.WeightedHeight
open SimpleGraph Problem

variable {V : Type*} {G : SimpleGraph V} (A : WeightedHeight G)

/-- A common value at the inserted point within the budgets of both
endpoints, even when the two half lengths are unequal. -/
lemma bridge_min {x y a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : |y - x| ≤ a + b) :
    |min (x + a) (y + b) - x| ≤ a ∧ |y - min (x + a) (y + b)| ≤ b := by
  obtain ⟨hl, hr⟩ := abs_le.mp h
  have hx : x - a ≤ min (x + a) (y + b) := le_min (by linarith) (by linarith)
  have hy : y - b ≤ min (x + a) (y + b) := le_min (by linarith) (by linarith)
  have hx' := min_le_left (x + a) (y + b)
  have hy' := min_le_right (x + a) (y + b)
  constructor <;> apply abs_le.mpr <;> constructor <;> linarith

variable [Fintype V] (T : Tight G)

/-- Upper cones from the two endpoints determine the extension at an
inserted point. -/
def extend (f : V → ℝ) (x : T.cutMesh A.loose) : ℝ :=
  match x.val with
  | .vertex v => f v
  | .inside v w _ _ _ _ =>
    min (f v + (A.apex v w - A.h v)) (f w + (A.apex v w - A.h w))

/-- Every original scalar contraction extends to the tightened graph. -/
lemma extend_edge (f : V → ℝ)
    (hf : ∀ v w, G.Adj v w → |f w - f v| ≤ A.len v w)
    {x y : T.cutMesh A.loose} (e : (T.subdivision (T.cutMesh A.loose)).Adj x y) :
    |A.extend T f y - A.extend T f x| ≤ A.adjusted T x y := by
  have hp : ∀ a b, T.Gap (T.cutMesh A.loose) a b →
      |A.extend T f b - A.extend T f a| ≤ A.adjusted T a b := by
    intro a b g
    refine T.cut_gap A.loose
      (P := fun s t => |A.extend T f t - A.extend T f s| ≤ A.adjusted T s t) ?_ ?_ g
    · intro v w e _ h
      rw [A.adjusted_whole T e h]
      exact hf _ _ e
    · intro v w e up h
      rw [A.adjusted_left T e up h, A.adjusted_right T e up h]
      obtain ⟨h₁, h₂⟩ := A.above h
      exact bridge_min (sub_nonneg.mpr h₁.le) (sub_nonneg.mpr h₂.le)
        ((hf v w e).trans_eq (A.apex_sum v w).symm)
  rcases e with h | h <;> obtain ⟨g⟩ := h
  · exact hp _ _ g
  · rw [abs_sub_comm, A.adjusted_symm]
    exact hp _ _ g

/-- Specialize to the distance from a fixed vertex in the original
graph. Both one-sided inequalities follow from the triangle inequality. -/
lemma distance_contraction (u v w : V) (e : G.Adj v w) :
    |distance G A.len u w - distance G A.len u v| ≤ A.len v w := by
  have h := A.lengths.dist_le_edge A.connected e
  have ht := A.lengths.triangle A.connected u w v
  rw [A.lengths.dist_symm A.connected w v] at ht
  exact abs_le.mpr ⟨by linarith only [ht, h],
    by linarith only [A.lengths.triangle A.connected u v w, h]⟩

/-- The new distance, restricted to the two old vertices. -/
def recovered (v w : V) :=
  distance (T.subdivision (T.cutMesh A.loose)) (A.adjusted T)
    (T.cutVertex A.loose v) (T.cutVertex A.loose w)

/-- No shortcut occurs through inserted points. -/
lemma original_le (v w : V) : distance G A.len v w ≤ A.recovered T v w := by
  let f := A.extend T (distance G A.len v)
  have hd : f (T.cutVertex A.loose w) - f (T.cutVertex A.loose v) = distance G A.len v w := by
    change distance G A.len v w - distance G A.len v v = _
    rw [A.lengths.dist_zero A.connected, sub_zero]
  obtain ⟨p, hp⟩ := (A.adjusted_lengths T).shortest (A.tightened T).connected
    (T.cutVertex A.loose v) (T.cutVertex A.loose w)
  rw [recovered, distance_eq hp, ← hd]
  exact along_walk (d := fun a b => f b - f a) (fun _ => sub_self _)
    (fun _ _ _ => by linarith)
    (fun _ _ e => (le_abs_self _).trans
      (A.extend_edge T _ (A.distance_contraction v) e)) p

/-- The upper bound on an old edge in its auxiliary orientation. -/
lemma recovered_up {v w : V} (e : G.Adj v w) (up : T.h v < T.h w) :
    A.recovered T v w ≤ A.len v w := by
  have gc := (A.tightened T).connected
  have hl := A.adjusted_lengths T
  by_cases h : A.loose v w
  · obtain ⟨e₁, e₂⟩ := T.cut_halves A.loose e up h
    apply (hl.triangle gc _ (T.cutMid A.loose e up h) _).trans
    apply (add_le_add (hl.dist_le_edge gc e₁) (hl.dist_le_edge gc e₂)).trans
    rw [A.adjusted_left T e up h, A.adjusted_right T e up h, A.apex_sum]
  · exact (hl.dist_le_edge gc (T.cut_whole A.loose e up h)).trans_eq
      (A.adjusted_whole T e h)

lemma recovered_edge (v w : V) (e : G.Adj v w) : A.recovered T v w ≤ A.len v w := by
  by_cases up : T.h v < T.h w
  · exact A.recovered_up T e up
  · rw [recovered, (A.adjusted_lengths T).dist_symm (A.tightened T).connected,
      A.lengths.symm _ _ e]
    exact A.recovered_up T e.symm (T.down e up)

/-- The equality is for every pair and for the original weighted
distance, without any proportionality assumption on the auxiliary
chart or the original triangle lengths. -/
theorem distance_preserved (v w : V) :
    distance (T.subdivision (T.cutMesh A.loose)) (A.tightened T).len
      (T.cutVertex A.loose v) (T.cutVertex A.loose w) = distance G A.len v w := by
  refine le_antisymm ?_ (A.original_le T v w)
  obtain ⟨p, hp⟩ := A.lengths.shortest A.connected v w
  rw [distance_eq hp]
  have gc := (A.tightened T).connected
  have hl := A.adjusted_lengths T
  exact along_walk (d := A.recovered T) (fun _ => hl.dist_zero gc _)
    (fun _ _ _ => hl.triangle gc _ _ _) (A.recovered_edge T) p

#print axioms bridge_min
#print axioms extend_edge
#print axioms distance_contraction
#print axioms original_le
#print axioms recovered_up
#print axioms recovered_edge
#print axioms distance_preserved

end GNRS.Trace.WeightedHeight
