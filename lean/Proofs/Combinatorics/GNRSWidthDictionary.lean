import Proofs.Combinatorics.GNRSWidthReversal

/-!
# A bounded set of references for each ordered anchor pair

A large point that can reverse must be close in level to the
opposite anchor. There are at most five scales' worth of such
points. All other field evaluations can be replaced by the field
at the anchor. Intermediate scales are retained only as levels,
and hence enter the lengths of the sorted lists, not the number
of lists.
-/

noncomputable section
open scoped Classical
namespace GNRS.Width
open Assembly Finset

variable {V : Type*} {A B : Set V} {π : V → V} {D : V → V → ℝ}
  {H R U W : V → ℝ} {p q v w : V} {k m n : ℕ}
  {M β φ ℓ η : ℝ}

/-- Number of possible field references at one side. -/
def refCount (m : ℕ) := m * 5 + 1

/-- Number of possible unperturbed levels at one side. -/
def levelCount (m n : ℕ) := refCount m + m * (n + 1)

/-- Data for the side of `v` in comparisons with the group of `w`.
The same choices work simultaneously for all the fields. -/
structure Entry (B : Set V) (π : V → V) (D : V → V → ℝ) (H : V → ℝ)
    (v w : V) (ℓ η : ℝ) (m n : ℕ) where
  refs : Set V
  points : Set V
  few : refs.ncard ≤ refCount m
  count : points.ncard ≤ levelCount m n
  approx : ∀ p ∈ B, ∀ q ∈ B, π p = v → π q = w → p ≠ q → 0 < D v w →
    |H p - H q| ≤ 3 * ℓ * D v w →
    ∃ r ∈ refs, ∃ x ∈ points, ∀ U, Field B D H U ℓ →
      |U p - (H x + (U r - H r))| ≤ η * D v w / 20

namespace Station

variable (S : Station D H R A B π k m M β) (P : Resolution M β φ ℓ η n)
include S P

/-- Crossover at the scale `φ ℓ D/M`. The grid spacing keeps a
reversal from having large points at both ends. -/
theorem large_close (hp : p ∈ B) (hq : q ∈ B) (ne : p ≠ q)
    {d : ℝ} (pos : 0 < d) (gap : |H p - H q| ≤ 3 * ℓ * d)
    (big : φ * ℓ * d < M * R p) : |H p - H (π q)| ≤ 213 * (φ * ℓ * d) := by
  have posφ := zero_lt_one.trans_le P.large
  have apart := mul_le_mul_of_nonneg_left ((S.apart _ hp _ hq ne).trans gap) posφ.le
  have factor := mul_le_mul_of_nonneg_right P.factor (le_min (S.nonneg hp) (S.nonneg hq))
  have small : M * R q ≤ φ * ℓ * d := by
    rcases le_total (R p) (R q) with le | le
    · rw [min_eq_left le] at apart factor
      linarith only [apart, factor, big]
    · rw [min_eq_right le] at apart factor
      linarith only [apart, factor]
  linarith only [small, gap, (S.offset q hq).2, abs_sub_le (H p) (H q) (H (π q)),
    mul_le_mul_of_nonneg_right P.large (mul_pos P.pos pos).le]

variable [Finite V]

/-- The recording lists exist even at coincident anchor pairs.
These pairs never realize a strict reversal. -/
theorem dictionary (hv : v ∈ A) (w : V) : Nonempty (Entry B π D H v w ℓ η m n) := by
  let d := D v w
  let t := φ * ℓ * d
  let large := {p | p ∈ B ∧ π p = v ∧ 0 < d ∧ t < M * R p ∧ |H p - H w| ≤ 213 * t}
  let middle := {p | p ∈ B ∧ π p = v ∧ 0 < d ∧ η * d / 10000 ≤ M * R p ∧ M * R p ≤ t}
  have hM := zero_lt_one.trans_le P.cover
  have hφ := zero_lt_one.trans_le P.large
  have big : large.ncard ≤ m * 5 := by
    rcases large.eq_empty_or_nonempty with empty | ⟨p, hp⟩
    · rw [empty, Set.ncard_empty]; exact Nat.zero_le _
    have ht : 0 < t := mul_pos (mul_pos hφ P.pos) hp.2.2.1
    have fld : Field B D H H 0 := by intro p _ q _; simp
    apply S.interval_count (n := 4) (W := 426 * t) hM le_rfl zero_le_one fld hv
      (div_pos ht hM)
    · intro z hz
      refine ⟨hz.1, hz.2.1, (div_le_iff₀ hM).mpr ?_⟩
      rw [mul_comm]
      exact hz.2.2.2.1.le
    · intro z hz y hy
      have tri := abs_sub_le (H z) (H w) (H y)
      rw [abs_sub_comm (H w)] at tri
      linarith only [tri, hz.2.2.2.2, hy.2.2.2.2]
    · have eq : 50 * M * (t / M) = 50 * t := by field_simp
      rw [eq, mul_div_mul_right _ _ ht.ne']
      norm_num
  have mids : middle.ncard ≤ m * (n + 1) := by
    apply S.scale_count hv
    · intro p hp
      have e := hp.2.2.2.1
      have pos := div_pos (mul_pos P.tol hp.2.2.1) (by norm_num : (0 : ℝ) < 10000)
      exact ⟨hp.1, hp.2.1, pos_of_mul_pos_right (pos.trans_le e) hM.le⟩
    · intro p hp q hq
      apply le_of_mul_le_mul_left _ hM
      have ratio := (div_le_iff₀ P.tol).mp P.range
      have ht : M * R p ≤ φ * ℓ * d := hp.2.2.2.2
      linarith only [ht, mul_le_mul_of_nonneg_right ratio hp.2.2.1.le,
        mul_le_mul_of_nonneg_left hq.2.2.2.1 (by positivity : (0 : ℝ) ≤ 2 ^ n)]
  have few : (insert v large).ncard ≤ refCount m :=
    (Set.ncard_insert_le _ _).trans (Nat.add_le_add_right big 1)
  refine ⟨insert v large, insert v large ∪ middle, few,
    (Set.ncard_union_le _ _).trans (Nat.add_le_add few mids), ?_⟩
  intro p hp q hq pv qw ne hd gap
  change 0 < d at hd
  by_cases bigp : t < M * R p
  · have close := S.large_close P hp hq ne hd gap bigp
    rw [qw] at close
    have mem : p ∈ insert v large := .inr ⟨hp, pv, hd, bigp, close⟩
    refine ⟨p, mem, p, .inl mem, ?_⟩
    intro U _
    rw [add_sub_cancel, sub_self, abs_zero]
    exact (div_pos (mul_pos P.tol hd) (by norm_num)).le
  have small := le_of_not_gt bigp
  have err (U) (hu : Field B D H U ℓ) :
      |(U p - H p) - (U v - H v)| ≤ η * d / 100 := by
    have e := (hu p hp _ (S.sub (S.anchor _ hp))).trans
      (mul_le_mul_of_nonneg_left (S.close p hp) P.pos.le)
    rw [pv] at e
    unfold t at small
    linarith only [e, mul_le_mul_of_nonneg_left small P.pos.le,
      mul_le_mul_of_nonneg_right P.precision hd.le]
  refine ⟨v, Set.mem_insert _ _, ?_⟩
  by_cases mid : η * d / 10000 ≤ M * R p
  · refine ⟨p, .inr ⟨hp, pv, hd, mid, small⟩, fun U hu => ?_⟩
    rw [← sub_sub]
    exact (err U hu).trans (by linarith only [mul_pos P.tol hd])
  · refine ⟨v, .inl (Set.mem_insert _ _), fun U hu => ?_⟩
    have e := (S.offset p hp).2
    rw [pv] at e
    have h := abs_le.mp (err U hu)
    change |U p - (H v + (U v - H v))| ≤ η * d / 20
    rw [abs_le]
    constructor <;> linarith only [h.1, h.2, (abs_le.mp e).1, (abs_le.mp e).2,
      lt_of_not_ge mid, mul_pos P.tol hd]

#print axioms Entry
#print axioms large_close
#print axioms dictionary

end Station
end GNRS.Width
