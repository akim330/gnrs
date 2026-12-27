import Proofs.Combinatorics.GNRSLocalEnvelope

/-!
# Local tight metric after shortening

In §8 of `Research/GNRSChangingLengths.md`, a small multiple of the
potential from (15) makes the envelope strictly increasing along every
uphill edge. This file compares the induced tight metric with the one
from the density, and proves the lower bound on each marked pair.
-/

noncomputable section
namespace GNRS.Trace.Patch
open SimpleGraph Problem

variable {V ι : Type*} {G : SimpleGraph V} {I : Finset ι}
  (A : Patch G I) {v w : V}

/-- Weight of the strict potential. -/
def δ := A.a / 8

/-- Multiplicative lower comparison, including the normalization by eight. -/
def c₀ := A.δ / 8000

/-- The new height, defined on the entire graph. -/
def U (v : V) := (A.envelope v + A.δ * A.P v) / 8

/-- The new edge lengths are tight for the new height by definition. -/
def ell (v w : V) := |A.U w - A.U v|

lemma δ_pos : 0 < A.δ := div_pos A.a_pos (by norm_num)

lemma δ_le : A.δ ≤ 1 := by unfold δ; linarith only [A.a_small]

lemma c₀_pos : 0 < A.c₀ := div_pos A.δ_pos (by norm_num)

lemma ell_symm (v w : V) : A.ell v w = A.ell w v := abs_sub_comm _ _

/-- A uniform scalar inequality on edges extends to every walk. -/
lemma cost_scale {l m : V → V → ℝ} {c : ℝ}
    (he : ∀ x y, G.Adj x y → c * l x y ≤ m x y) (p : G.Walk v w) :
    c * Signed.cost l p ≤ Signed.cost m p := by
  induction p with
  | nil => simp only [Signed.cost_nil, mul_zero, le_refl]
  | cons e p ih =>
    rw [Signed.cost_cons, Signed.cost_cons, mul_add]
    exact add_le_add (he _ _ e) ih

variable [Fintype V]

/-- Both estimates compare against the same density integral. -/
theorem uphill (e : G.Adj v w) (up : A.h v < A.h w) :
    A.U v < A.U w ∧ A.c₀ * A.m v w ≤ A.ell v w ∧ A.ell v w ≤ A.m v w := by
  obtain ⟨h₁, h₂⟩ := A.envelope_inc e up
  obtain ⟨hp, hp₁, hp₂⟩ := A.inc _ _ e up
  have hs : A.U v < A.U w := by
    unfold U
    exact div_lt_div_of_pos_right (add_lt_add_of_le_of_lt h₁
      (mul_lt_mul_of_pos_left hp A.δ_pos)) (by norm_num)
  refine ⟨hs, ?_⟩
  rw [ell, abs_of_pos (sub_pos.mpr hs)]
  unfold U c₀
  constructor
  · linarith only [h₁, mul_le_mul_of_nonneg_left hp₁ A.δ_pos.le]
  · have hm := A.hm.pos v w e
    linarith only [h₂, mul_le_mul_of_nonneg_left hp₂ A.δ_pos.le,
      mul_le_mul_of_nonneg_right A.δ_le hm.le, hm]

/-- Transfer the bounds to either orientation of an edge. -/
theorem ell_bounds (e : G.Adj v w) :
    A.c₀ * A.m v w ≤ A.ell v w ∧ A.ell v w ≤ A.m v w := by
  by_cases up : A.h v < A.h w
  · exact (A.uphill e up).2
  · rw [A.hm.symm _ _ e, A.ell_symm v w]
    exact (A.uphill e.symm (A.toTight.down e up)).2

lemma ell_pos (e : G.Adj v w) : 0 < A.ell v w :=
  lt_of_lt_of_le (mul_pos A.c₀_pos (A.hm.pos _ _ e)) (A.ell_bounds e).1

lemma ell_lengths : Lengths G A.ell :=
  ⟨fun _ _ e => A.ell_pos e, fun v w _ => A.ell_symm v w⟩

/-- This graph has the original vertices, edges, and orientation. Only
the heights and lengths change. -/
def changed : Tight G where
  connected := A.connected
  len := A.ell
  h := A.U
  pos := A.ell_lengths.pos
  tight := fun _ _ _ => rfl

/-- In particular any suffix of an original witness costs at most its
old length in the changed metric. -/
lemma cost_le (p : G.Walk v w) :
    Signed.cost A.ell p ≤ Signed.cost A.len p := by
  simpa only [one_mul] using cost_scale (c := 1) (l := A.ell) (m := A.len)
    (fun x y e => by rw [one_mul]; exact (A.ell_bounds e).2.trans (A.short x y e)) p

/-- Compare the metrics by applying opposite comparisons to shortest
walks for the respective length functions. -/
theorem dist_bounds (v w : V) :
    A.c₀ * distance G A.m v w ≤ distance G A.ell v w ∧
      distance G A.ell v w ≤ distance G A.m v w := by
  constructor
  · obtain ⟨p, hp⟩ := A.ell_lengths.shortest A.connected v w
    rw [distance_eq hp]
    exact (mul_le_mul_of_nonneg_left (A.hm.dist_le A.connected p) A.c₀_pos.le).trans
      (cost_scale (fun _ _ e => (A.ell_bounds e).1) p)
  · obtain ⟨p, hp⟩ := A.hm.shortest A.connected v w
    rw [distance_eq hp]
    apply (A.ell_lengths.dist_le A.connected p).trans
    simpa only [one_mul] using cost_scale (c := 1) (l := A.ell) (m := A.m)
      (fun _ _ e => by rw [one_mul]; exact (A.ell_bounds e).2) p

lemma size_nonneg (i : ι) : 0 ≤ A.size i := A.lengths.dist_nonneg A.connected _ _

/-- The symmetric marked estimate suffices even for a zero demand. -/
theorem marked_third {i : ι} (hi : i ∈ I) :
    A.size i / 3 ≤ distance G A.m (A.x i) (A.y i) := by
  have h := A.marked i hi (A.y i)
  have hp := A.size_nonneg i
  have hb := mul_le_mul_of_nonneg_right A.τ_small hp
  unfold size at *
  linarith only [h, hp, hb]

/-- The new distance of a successful demand still controls its original
length, independently of the scale radius. -/
theorem marked_lower {i : ι} (hi : i ∈ I) :
    A.c₀ * A.size i / 3 ≤ distance G A.ell (A.x i) (A.y i) := by
  rw [mul_div_assoc]
  exact (mul_le_mul_of_nonneg_left (A.marked_third hi) A.c₀_pos.le).trans
    (A.dist_bounds _ _).1

#print axioms δ_pos
#print axioms δ_le
#print axioms c₀_pos
#print axioms ell_symm
#print axioms cost_scale
#print axioms uphill
#print axioms ell_bounds
#print axioms ell_pos
#print axioms ell_lengths
#print axioms changed
#print axioms cost_le
#print axioms dist_bounds
#print axioms size_nonneg
#print axioms marked_third
#print axioms marked_lower

end GNRS.Trace.Patch
