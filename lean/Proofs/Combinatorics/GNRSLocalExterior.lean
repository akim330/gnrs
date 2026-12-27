import Proofs.Combinatorics.GNRSLocalSuffix

/-!
# The remote connected set for the local law

This proves the separation claims in §8 of `Research/GNRSChangingLengths.md`.
A small set for the shortened metric is small for the old metric by (16).
The root component outside the old ball of radius `R / 3` is then remote
even in the shortened metric. Every geodesic for the new tight lengths
between vertices of the small set avoids this component.
-/

noncomputable section
namespace GNRS.Trace.Patch
open SimpleGraph Problem

variable {V ι : Type*} {G : SimpleGraph V} {I : Finset ι}

/-- A set `T` at one scale, its reference point `p`, and the root `o`.
The global inequality includes its additive scale error. -/
structure Zone (A : Patch G I) (T : Set V) where
  p : V
  o : V
  R : ℝ
  b : ℝ
  mem : p ∈ T
  scale_pos : 0 < R
  small : b ≤ 1 / 1000000
  tiny : A.τ ≤ b / 1000
  gap : b < A.c₀ / 1000
  diam : ∀ v ∈ T, ∀ w ∈ T, distance G A.m v w ≤ b * R
  global : ∀ v w, distance G A.len v w ≤ (distance G A.m v w + A.τ * R) / (1 - A.τ)

namespace Zone
variable {A : Patch G I} {T : Set V} (B : Zone A T) {v w z : V}

/-- The boundary is included so that the geometric exterior of a
witness gives a walk in the induced graph without a limiting argument. -/
def far : Set V := {z | B.R / 3 ≤ distance G A.len z B.p}

/-- Vertices of the root component, viewed as a subset of the original
vertex type. The set is empty if the root fails the distance test. -/
def Z : Set V := {z | ∃ (ho : B.o ∈ B.far) (hz : z ∈ B.far),
  (G.induce B.far).Reachable ⟨B.o, ho⟩ ⟨z, hz⟩}

lemma far_of_mem (hz : z ∈ B.Z) : B.R / 3 ≤ distance G A.len z B.p := by
  obtain ⟨_, h, _⟩ := hz
  exact h

/-- Any one start in the root component guarantees that the root lies
in that component too. -/
lemma root_mem (hne : B.Z.Nonempty) : B.o ∈ B.Z := by
  obtain ⟨_, ho, _⟩ := hne
  exact ⟨ho, ho, .rfl⟩

/-- Every intermediate vertex of a walk from the root in the far graph
is still reachable there. Restrict the whole walk to the component. -/
theorem connected (hne : B.Z.Nonempty) : (G.induce B.Z).Connected := by
  refine (connected_iff_exists_forall_reachable _).mpr ⟨⟨B.o, B.root_mem hne⟩, ?_⟩
  rintro ⟨x, ho, hx, ⟨p⟩⟩
  let q := p.map (Embedding.induce B.far).toHom
  have hq : ∀ y ∈ q.support, y ∈ B.Z := by
    intro y hy
    unfold q at hy
    rw [Walk.support_map] at hy
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    exact ⟨ho, z.property, Walk.reachable_of_mem_support p.start_mem_support hz⟩
  exact ⟨q.induce _ hq⟩

/-- Convert the network exterior conclusion of the witness extraction
using exact agreement of the two original vertex metrics. -/
theorem mem_of_outside {X : Type*} [MetricSpace X] (N : Network X V G)
    (hd : ∀ x y, distance G A.len x y = dist (N.pt x) (N.pt y))
    (hz : N.Outside B.o z (N.pt B.p) (B.R / 3)) : z ∈ B.Z := by
  have hfar : B.far = {x | B.R / 3 ≤ dist (N.pt x) (N.pt B.p)} := by
    ext x
    simp only [far, Set.mem_ofPred_eq, hd]
  unfold Z
  rw [hfar]
  exact hz

variable [Fintype V]

omit [Fintype V] in
/-- Clear the positive denominator in (16). -/
lemma original_bound (v w : V) :
    distance G A.len v w * (1 - A.τ) ≤ distance G A.m v w + A.τ * B.R :=
  (le_div_iff₀ (by linarith only [A.τ_small] : 0 < 1 - A.τ)).mp (B.global v w)

/-- The additive error is absorbed by the diameter allowance. -/
theorem old_diam (hv : v ∈ T) (hw : w ∈ T) : distance G A.len v w ≤ 2 * B.b * B.R := by
  have hd := A.lengths.dist_nonneg A.connected v w
  linarith only [B.original_bound v w, B.diam v hv w hw, hd,
    mul_le_mul_of_nonneg_right A.τ_small hd,
    mul_le_mul_of_nonneg_right B.tiny B.scale_pos.le]

/-- Thus changing the center from a demand to the common reference
point still permits the exterior radius `R / 3`. -/
theorem shift (hv : v ∈ T) : B.R / 3 + distance G A.len B.p v ≤ B.R := by
  linarith only [B.old_diam B.mem hv, mul_le_mul_of_nonneg_right B.small B.scale_pos.le,
    B.scale_pos]

/-- Even the shortened distance separates the two sets. -/
theorem separate (hv : v ∈ T) (hz : z ∈ B.Z) : B.R / 4 ≤ distance G A.m v z := by
  have hd := A.lengths.dist_nonneg A.connected v z
  have ht := A.lengths.triangle A.connected z v B.p
  rw [A.lengths.dist_symm A.connected z v] at ht
  linarith only [B.far_of_mem hz, ht, B.old_diam hv B.mem, B.original_bound v z,
    mul_le_mul_of_nonneg_right A.τ_small hd, mul_le_mul_of_nonneg_right A.τ_small B.scale_pos.le,
    mul_le_mul_of_nonneg_right B.small B.scale_pos.le, B.scale_pos]

theorem disjoint : Disjoint T B.Z := by
  apply Set.disjoint_left.mpr
  intro z ht hz
  have h := B.separate ht hz
  rw [A.hm.dist_zero A.connected] at h
  linarith only [h, B.scale_pos]

/-- The entire diameter in the changed metric is strictly smaller than
the cost of reaching any one exterior vertex. -/
theorem closer (hv : v ∈ T) (hw : w ∈ T) (hz : z ∈ B.Z) :
    distance G A.ell v w < distance G A.ell v z := by
  have h := mul_le_mul_of_nonneg_left (B.separate hv hz) A.c₀_pos.le
  have hc := mul_pos A.c₀_pos B.scale_pos
  linarith only [(A.dist_bounds v w).2, B.diam v hv w hw, (A.dist_bounds v z).1,
    h, hc, mul_lt_mul_of_pos_right B.gap B.scale_pos]

/-- Every shortest walk avoids the exterior. A visit would already
cost too much in the prefix ending at that visit. -/
theorem avoids (hv : v ∈ T) (hw : w ∈ T) {p : G.Walk v w}
    (hp : Signed.Minimizes A.ell p) (hz : z ∈ p.support) : z ∉ B.Z := by
  classical
  intro h
  have hs := B.closer hv hw h
  rw [distance_eq hp, ← p.take_spec hz, Signed.cost_append] at hs
  exact hs.not_ge ((A.ell_lengths.dist_le A.connected _).trans
    (le_add_of_nonneg_right (A.ell_lengths.cost_nonneg _)))

#print axioms far_of_mem
#print axioms root_mem
#print axioms connected
#print axioms mem_of_outside
#print axioms original_bound
#print axioms old_diam
#print axioms shift
#print axioms separate
#print axioms disjoint
#print axioms closer
#print axioms avoids

end Zone
end GNRS.Trace.Patch
