import Proofs.Combinatorics.GNRSTightHeight
import Proofs.Combinatorics.GNRSLocalRows

/-!
# Rescaling the tight prescribed-height problem

The dyadic levels used before `eq:goal` of `Papers/gnrs-article.tex`
can be indexed by natural numbers after a common dilation. Multiply
every length and height by one positive factor. The factor multiplies
every walk cost and every distance exactly. Divide all row weights by
that same factor at the end. This leaves the distortion constant
unchanged and recovers the original one-mass differences.
-/

noncomputable section
namespace GNRS
open SimpleGraph Problem Assembly

variable {V W : Type*} {G : SimpleGraph V}

namespace Assembly.Law

lemma scale_oneMass (L : Law V) (a : ℝ) (ha : 0 ≤ a) (v : V) :
    (L.scale a ha).oneMass v = a * L.oneMass v := by
  simp only [oneMass, scale, Finset.mul_sum, mul_ite, mul_zero]
  rfl

/-- Restricting a law uses exactly the old weights, even on rows which
become constant after the restriction. -/
def pullback (L : Law W) (f : V → W) : Law V where
  Ω := L.Ω
  finite := L.finite
  w := L.w
  pos := L.pos
  bit i v := L.bit i (f v)

lemma pullback_cost (L : Law W) (f : V → W) (v z : V) :
    (L.pullback f).cost v z = L.cost (f v) (f z) := rfl

lemma pullback_oneMass (L : Law W) (f : V → W) (v : V) :
    (L.pullback f).oneMass v = L.oneMass (f v) := rfl

end Assembly.Law

namespace Trace.Tight
variable (T : Tight G) (r : ℝ) (hr : 0 < r)

/-- Rescale all lengths and heights at once. -/
def dilate : Tight G where
  connected := T.connected
  len v w := r * T.len v w
  h v := r * T.h v
  pos _ _ e := mul_pos hr (T.pos _ _ e)
  tight v w e := by rw [T.tight v w e, ← mul_sub, abs_mul, abs_of_pos hr]

lemma dilate_cost {v w : V} (p : G.Walk v w) :
    Signed.cost (T.dilate r hr).len p = r * Signed.cost T.len p := by
  induction p with
  | nil => simp only [Signed.cost_nil, mul_zero]
  | cons e p ih =>
    rw [Signed.cost_cons, Signed.cost_cons, ih, mul_add]
    rfl

lemma positive_lengths : Lengths G T.len := ⟨T.pos, fun _ _ e => T.symm e⟩

variable [Fintype V]

/-- The same shortest walk works for both sets of lengths. -/
lemma dilate_distance (v w : V) :
    Problem.distance G (T.dilate r hr).len v w = r * Problem.distance G T.len v w := by
  obtain ⟨p, hp⟩ := T.positive_lengths.shortest T.connected v w
  have hq : Signed.Minimizes (T.dilate r hr).len p := by
    intro q
    rw [T.dilate_cost r hr p, T.dilate_cost r hr q]
    exact mul_le_mul_of_nonneg_left (hp q) hr.le
  rw [distance_eq hp, distance_eq hq, T.dilate_cost r hr p]

/-- Assign the number one to diagonal entries for this minimization
only. A positive minimum exists even on a one-vertex graph. -/
theorem normalize :
    ∃ (a : ℝ) (ha : 0 < a), ∀ v w, v ≠ w → 1 ≤ Problem.distance G (T.dilate a ha).len v w := by
  classical
  let f : V × V → ℝ := fun p => if p.1 = p.2 then 1 else Problem.distance G T.len p.1 p.2
  obtain ⟨v⟩ := T.connected.nonempty
  obtain ⟨p, _, hp⟩ := Finset.exists_min_image Finset.univ f ⟨(v,v), Finset.mem_univ _⟩
  have h : 0 < f p := by
    unfold f
    split
    · exact zero_lt_one
    · rename_i ne
      exact T.positive_lengths.dist_pos T.connected ne
  refine ⟨(f p)⁻¹, inv_pos.mpr h, ?_⟩
  intro x y hxy
  rw [T.dilate_distance, one_le_inv_mul₀ h]
  have h' := hp (x,y) (Finset.mem_univ _)
  simpa only [f, ite_eq_right hxy] using h'

/-- Undo the dilation on a single law of the scaled graph. -/
theorem unscale {c : ℝ} (L : Law V)
    (hh : ∀ v z, L.oneMass v - L.oneMass z = (T.dilate r hr).h v - (T.dilate r hr).h z)
    (hd : ∀ v z, c * Problem.distance G (T.dilate r hr).len v z ≤ L.cost v z ∧
      L.cost v z ≤ Problem.distance G (T.dilate r hr).len v z) :
    ∃ M : Law V, (∀ v z, M.oneMass v - M.oneMass z = T.h v - T.h z) ∧
      ∀ v z, c * Problem.distance G T.len v z ≤ M.cost v z ∧ M.cost v z ≤ Problem.distance G T.len v z := by
  refine ⟨L.scale r⁻¹ (inv_pos.mpr hr).le, ?_, ?_⟩
  · intro v z
    rw [Law.scale_oneMass, Law.scale_oneMass, ← mul_sub, hh]
    change r⁻¹ * (r * T.h v - r * T.h z) = _
    rw [← mul_sub, inv_mul_cancel_left₀ hr.ne']
  · intro v z
    have h := hd v z
    rw [T.dilate_distance, mul_left_comm] at h
    rw [Law.scale_cost, le_inv_mul_iff₀ hr, inv_mul_le_iff₀ hr]
    exact h

#print axioms Law.scale_oneMass
#print axioms Law.pullback_cost
#print axioms Law.pullback_oneMass
#print axioms dilate
#print axioms dilate_cost
#print axioms positive_lengths
#print axioms dilate_distance
#print axioms normalize
#print axioms unscale

end Trace.Tight
end GNRS
