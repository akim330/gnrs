import Proofs.Combinatorics.GNRSWidthProxy
import Proofs.Combinatorics.GNRSSteinerWalk

/-!
# Moving between interpolation proxies

Stop a shortest path from the current vertex to the destination
at the first later vertex at distance at least half the current
scale. The previous vertex is still in the current proxy cell.
A zero scale thus moves across exactly one edge. Neither an upper
bound on edge lengths nor a subdivision of the graph is necessary.
-/

noncomputable section
open scoped Classical
namespace GNRS.Width.Display
open SimpleGraph Problem Assembly Finset

universe u

variable {V : Type u} {G : SimpleGraph V} {n k : ℕ} {l : V → V → ℝ}
  {T : Decomposition G n} {a : ℝ} {h : V → ℝ} (P : Display T l h k a)

  {x y z v w : V} {p q : P.X} {u u' : ℝ}

variable [Fintype V]
include P

/-- The first qualifying step on a geodesic, retaining its last edge. -/
theorem exit_step (ne : z ≠ y) {R : ℝ} (hr : 0 ≤ R) (enough : R ≤ 2 * distance G l z y) :
    ∃ v w, G.Adj v w ∧ distance G l z v ≤ R ∧
      0 < distance G l z w ∧ R ≤ 2 * distance G l z w ∧
      distance G l z y = distance G l z w + distance G l w y := by
  let S : Set V := {v | z = v ∨ 2 * distance G l z v < R}
  obtain ⟨path, min⟩ := P.hl.shortest P.gc z y
  rcases Steiner.first_exit S path (.inl rfl) with all | ⟨v, w, t, e, s, rfl, pre, out⟩
  · exact ((all _ path.end_mem_support).elim ne enough.not_gt).elim
  have nw : z ≠ w := fun eq => out (.inl eq)
  refine ⟨v, w, e, ?_, P.hl.dist_pos P.gc nw, le_of_not_gt (fun h => out (.inr h)), ?_⟩
  · rcases pre _ t.end_mem_support with rfl | near
    · exact (P.hl.dist_zero P.gc _).trans_le hr
    · linarith only [near, hr]
  · apply le_antisymm (P.hl.triangle P.gc z w y)
    have eq := distance_eq min
    rw [Signed.cost_append, Signed.cost_cons] at eq
    linarith only [eq, P.hl.dist_le P.gc t, P.hl.dist_le_edge P.gc e, P.hl.dist_le P.gc s,
      P.hl.triangle P.gc z v w]

/-- An increment of the interpolation lies between the prescribed
fraction of path length and the full step length. -/
theorem increment (ne : x ≠ y) (rise : a * distance G l x y ≤ h y - h x)
    (step : distance G l x w = distance G l x z + distance G l z w) :
    a * distance G l z w ≤ linear (distance G l) h x y w - linear (distance G l) h x y z ∧
    linear (distance G l) h x y w - linear (distance G l) h x y z ≤ distance G l z w := by
  have pos := P.hl.dist_pos P.gc ne
  have dz := P.hl.dist_nonneg P.gc z w
  have lo : a ≤ (h y - h x) / distance G l x y := (le_div_iff₀ pos).mpr rise
  have hi : (h y - h x) / distance G l x y ≤ 1 := by
    rw [div_le_iff₀ pos, one_mul, P.hl.dist_symm P.gc]
    exact (le_abs_self _).trans (P.lip y x)
  unfold linear
  rw [step]
  constructor <;> linarith only [mul_le_mul_of_nonneg_right lo dz,
    mul_le_mul_of_nonneg_right hi dz]

/-- The absolute discrepancy grows by at most twice the length. -/
theorem discrepancy (z w : V) (lo : a * distance G l z w ≤ u' - u)
    (hi : u' - u ≤ distance G l z w) : |u' - h w| ≤ |u - h z| + 2 * distance G l z w := by
  have dh : |h z - h w| ≤ distance G l z w := P.lip z w
  have pos := mul_nonneg P.pos.le (P.hl.dist_nonneg P.gc z w)
  have du : |u' - u| ≤ distance G l z w := abs_le.mpr ⟨by linarith only [lo, pos, hi], hi⟩
  linarith only [abs_sub_le u' u (h w), abs_sub_le u (h z) (h w), du, dh]

/-- Enough distance remains to apply the exit step. -/
theorem enough (ne : x ≠ y) (rise : a * distance G l x y ≤ h y - h x)
    (onpath : distance G l x y = distance G l x z + distance G l z y)
    (proxy : P.Proxy z (linear (distance G l) h x y z) p) :
    P.R p ≤ 2 * distance G l z y := by
  obtain ⟨lo, hi⟩ := P.increment ne rise onpath
  rw [P.linear_right] at lo hi
  have tri := abs_sub_le (linear (distance G l) h x y z) (h y) (h z)
  rw [abs_sub_comm _ (h y)] at tri
  have lip := P.lip y z
  rw [P.hl.dist_symm P.gc] at lip
  have pos := mul_nonneg P.pos.le (P.hl.dist_nonneg P.gc z y)
  rw [abs_of_nonneg (pos.trans lo)] at tri
  linarith only [hi, tri, lip, proxy.low, P.R_nonneg p,
    mul_le_mul_of_nonneg_right (cover_pos k) (P.R_nonneg p)]

/-- The destination proxy scale is controlled by the step length
even when a single heavy edge overshoots the threshold. -/
theorem next_scale (left : P.Proxy z u p) (right : P.Proxy w u' q)
    (step : P.R p ≤ 2 * distance G l z w) (lo : a * distance G l z w ≤ u' - u)
    (hi : u' - u ≤ distance G l z w) : P.R q ≤ 5 * distance G l z w := by
  have hm : (0 : ℝ) < coverBound k := zero_lt_one.trans_le (cover_pos k)
  apply le_of_mul_le_mul_left _ hm
  linarith only [P.discrepancy z w lo hi, left.high, right.low,
    mul_le_mul_of_nonneg_left step hm.le, P.hl.dist_nonneg P.gc z w,
    mul_le_mul_of_nonneg_right (cover_pos k) (P.hl.dist_nonneg P.gc z w)]

#print axioms exit_step
#print axioms increment
#print axioms discrepancy
#print axioms enough
#print axioms next_scale

end GNRS.Width.Display
