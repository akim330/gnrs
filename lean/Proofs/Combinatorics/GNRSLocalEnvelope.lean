import Proofs.Combinatorics.GNRSDirected
import Proofs.Combinatorics.GNRSRealPoints

/-!
# The upper envelope for the local law

This is the first part of §8 of `Research/GNRSChangingLengths.md`.
The list `I` consists of demands which passed the same local probe. We work
on the whole finite refinement, including vertices outside the chosen part.
The probe is the sum of twice the chosen height and one contraction,
divided by three. A shortest walk for the *original* lengths bounds its
drop by the height defect with a third of the distance to spare. Thus
the endpoint form of (17) suffices for the envelope comparison.
-/

noncomputable section
namespace GNRS.Trace
open SimpleGraph Problem Network

variable {V ι : Type*} {G : SimpleGraph V} {I : Finset ι}

/-- Data at one scale and one nonempty collection of successes. The signed
height `h` of the underlying tight graph incorporates the choice of sign.
Here `m` is the new length from the density, `P` comes from (15), and
`marked`, `marked_dir` are the two inequalities in (17). -/
structure Patch (G : SimpleGraph V) (I : Finset ι) extends Tight G where
  ne : I.Nonempty
  x : ι → V
  y : ι → V
  m : V → V → ℝ
  hm : Lengths G m
  short : ∀ v w, G.Adj v w → m v w ≤ len v w
  P : V → ℝ
  inc : ∀ v w, G.Adj v w → h v < h w →
    P v < P w ∧ m v w / 1000 ≤ P w - P v ∧ P w - P v ≤ 2001 * m v w / 1000
  f : V → ℝ
  contract : ∀ v w, f v - f w ≤ distance G len v w
  a : ℝ
  a_pos : 0 < a
  a_small : a ≤ 1
  τ : ℝ
  τ_small : τ ≤ 1 / 1000
  marked : ∀ i ∈ I, ∀ v, distance G len (x i) v ≤
    2 * distance G m (x i) v + 2 * τ * distance G len (x i) v +
      τ * distance G len (x i) (y i)
  marked_dir : ∀ i ∈ I, ∀ v, distance G len (x i) v - h v + h (x i) ≤
    2 * distance G (directed h m) (x i) v + 4 * τ * distance G len (x i) v +
      2 * τ * distance G len (x i) (y i)

namespace Patch
variable (A : Patch G I) {i : ι} {v w : V}

/-- Original length of a demand. -/
def size (i : ι) := distance G A.len (A.x i) (A.y i)

/-- Height used for the local test. -/
def u (v : V) := (2 * A.h v + A.f v) / 3

/-- The asymmetric cone based at the first endpoint. -/
def cone (v : V) (i : ι) :=
  A.u (A.x i) - 2 * A.τ * A.size i - 2 * distance G (directed A.h A.m) (A.x i) v

/-- Pointwise maximum of the cones. No default value is needed, since
empty demand lists are handled separately by the zero law. -/
def envelope (v : V) := I.sup' A.ne (A.cone v)

lemma lengths : Lengths G A.len :=
  ⟨A.pos, fun _ _ e => A.toTight.symm e⟩

lemma cone_le (hi : i ∈ I) (v : V) : A.cone v i ≤ A.envelope v :=
  Finset.le_sup' _ hi

variable [Fintype V]

/-- Tightness gives the signed height inequality in either orientation. -/
lemma rise_le (v w : V) : A.h w - A.h v ≤ distance G A.len v w := by
  obtain ⟨p, hp⟩ := A.lengths.shortest A.connected v w
  rw [distance_eq hp]
  exact along_walk (d := fun r s => A.h s - A.h r)
    (fun _ => sub_self _) (fun _ _ _ => by linarith)
    (fun r s e => (le_abs_self _).trans_eq (A.tight r s e).symm) p

/-- The spare third in the test height pays for the distance error in
the asymmetric marked estimate. -/
lemma drop_le (v w : V) :
    A.u v - A.u w ≤ distance G A.len v w - A.h w + A.h v - distance G A.len v w / 3 := by
  unfold u
  linarith only [A.rise_le v w, A.contract v w]

/-- The envelope underestimates the probe everywhere. -/
theorem envelope_le (v : V) : A.envelope v ≤ A.u v := by
  apply Finset.sup'_le
  intro i hi
  have h := mul_le_mul_of_nonneg_right A.τ_small (A.lengths.dist_nonneg A.connected (A.x i) v)
  unfold cone size
  linarith only [A.drop_le (A.x i) v, A.marked_dir i hi v, h,
    A.lengths.dist_nonneg A.connected (A.x i) v]

/-- At a center the loss is at most twice the marked error. -/
theorem center_le (hi : i ∈ I) :
    A.u (A.x i) - 2 * A.τ * A.size i ≤ A.envelope (A.x i) := by
  simpa only [cone, directed_dist_self A.connected A.hm, mul_zero, sub_zero] using
    A.cone_le hi (A.x i)

/-- Upward travel is free and downward travel costs at most twice the
shortened edge length. Both inequalities pass to the same maximum. -/
theorem envelope_inc (e : G.Adj v w) (up : A.h v < A.h w) :
    A.envelope v ≤ A.envelope w ∧ A.envelope w ≤ A.envelope v + 4 * A.m v w := by
  constructor
  · apply Finset.sup'_le
    intro i hi
    refine le_trans ?_ (A.cone_le hi w)
    have ht := directed_triangle A.connected A.hm A.h (A.x i) v w
    rw [directed_dist_up A.connected A.hm e up] at ht
    unfold cone
    linarith only [ht]
  · apply Finset.sup'_le
    intro i hi
    refine le_trans ?_ (add_le_add_left (A.cone_le hi v) _)
    unfold cone
    linarith only [directed_triangle A.connected A.hm A.h (A.x i) w v,
      directed_dist_back A.connected A.hm e up]

#print axioms lengths
#print axioms cone_le
#print axioms rise_le
#print axioms drop_le
#print axioms envelope_le
#print axioms center_le
#print axioms envelope_inc

end Patch
end GNRS.Trace
