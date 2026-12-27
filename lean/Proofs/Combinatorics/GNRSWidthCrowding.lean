import Proofs.Combinatorics.GNRSWidthGroup
import Proofs.Combinatorics.GNRSWidthAvoidCount

/-!
# Counting possible witnesses for a fixed paying row

A negative sweep row may pay for many old patterns. At a fixed
ordered pair of anchors every possible active witness lies in one
mean-level interval of width `a D`. Retain the witnesses of scale
at least `η D` and replace all smaller ones by their common anchor
in the upper estimate. This uses one more counting center and
enlarges each old interval by a factor depending only on the cover.
-/

noncomputable section
open scoped Classical
namespace GNRS.Width
open Assembly Finset

variable {V : Type*} {B A : Set V} {π : V → V} {D : V → V → ℝ}
  {f u : V → ℝ} {p q v w : V} {F : (V → Bool) → ℝ}
  {L N : Law V} {a η : ℝ} {b c : V → Bool}

variable {H R : V → ℝ} {k m n : ℕ} {M β ℓ ρ : ℝ}

/-- Field bound on one station, written in terms of the resulting
level rather than the perturbation. -/
def Field (B : Set V) (D : V → V → ℝ) (H f : V → ℝ) (ℓ : ℝ) : Prop :=
  ∀ p ∈ B, ∀ q ∈ B, |(f p - H p) - (f q - H q)| ≤ ℓ * D p q

/-- Potential active witnesses for the paying row, above a cutoff. -/
def candidates (B : Set V) (π : V → V) (f R : V → ℝ) (v w : V) (ρ : ℝ)
    (c : V → Bool) : Set V :=
  {p | p ∈ B ∧ π p = v ∧ ρ ≤ R p ∧ c p = true ∧
    ∃ q ∈ B, π q = w ∧ f p ≤ f q ∧ c q = false}

/-- An old threshold bracketed by a pair of levels in a fixed window. -/
def band (B : Set V) (u : V → ℝ) (M ρ : ℝ) (v : V) (b : V → Bool) : Prop :=
  ∃ p ∈ B, ∃ q ∈ B, b p = true ∧ b q = false ∧
    u p ≤ u v + 300 * M * ρ ∧ u v - (300 * M + 1) * ρ ≤ u q

theorem candidate_width (diag : D v v = 0) (neg : Law.Nested B (tilt π D f a v) c)
    (hp : p ∈ candidates B π f R v w ρ c) (hq : q ∈ candidates B π f R v w ρ c) :
    f p - f q ≤ a * D v w := by
  obtain ⟨_, _, _, _, t, ht, anc, le, off⟩ := hp
  obtain ⟨hq, eq, _, on, _⟩ := hq
  have lt : tilt π D f a v t < tilt π D f a v q := by
    by_contra! ge
    have bad := neg q hq t ht ge on
    simp [off] at bad
  simp only [tilt, anc, eq, diag, mul_zero, sub_zero] at lt
  linarith only [lt, le]

variable [Fintype V]

theorem candidate_count (S : Station D H R A B π k m M β) (hv : v ∈ A)
    (hM : 0 < M) (hℓ : 0 ≤ ℓ) (small : ℓ ≤ 1) (mean : Field B D H f ℓ)
    (diag : D v v = 0) (hd : 0 < D v w) (he : 0 < η)
    (ratio : 6 + a / (50 * M * η) ≤ 2 ^ n)
    (neg : Law.Nested B (tilt π D f a v) c) :
    (candidates B π f R v w (η * D v w) c).ncard ≤ m * (n + 1) := by
  apply S.interval_count (W := a * D v w) hM hℓ small mean hv (mul_pos he hd)
  · intro p hp
    exact ⟨hp.1, hp.2.1, hp.2.2.1⟩
  · intro p hp q hq
    exact abs_sub_le_iff.mpr
      ⟨candidate_width diag neg hp hq, candidate_width diag neg hq hp⟩
  · rw [← mul_assoc, mul_div_mul_right _ _ hd.ne']
    exact ratio

omit [Fintype V] in
/-- Each old row qualifying for a given payment falls into one of
the counted intervals. -/
theorem locate (S : Station D H R A B π k m M β) (hM : 0 < M) (hℓ : 0 ≤ ℓ) (small : ℓ ≤ 1)
    (old : Field B D H u ℓ) (narrow : Narrow B π D f u η) (he : 0 < η) (hd : 0 < D v w)
    (nest : Law.Nested B u b) (hit : Shared B π f v w b c) :
    ∃ z ∈ insert v (candidates B π f R v w (η * D v w) c), band B u M (η * D v w) z b := by
  obtain ⟨p, hp, q, hq, pv, qw, le, on, off, yes, no⟩ := hit
  have lt : u q < u p := by
    by_contra! ge
    have bad := nest p hp q hq ge on
    simp [off] at bad
  have gap := (narrow p hp q hq le lt).1
  rw [pv, qw] at gap
  by_cases large : η * D v w ≤ R p
  · refine ⟨p, Set.mem_insert_of_mem _ ⟨hp, pv, large, yes, q, hq, qw, le, no⟩,
      p, hp, q, hq, on, off, ?_, ?_⟩
    · exact le_add_of_nonneg_right (by positivity)
    · linarith only [gap, mul_pos hM (mul_pos he hd)]
  · have bound := (S.level_offset hM hℓ small old hp).2
    rw [pv] at bound
    have close := bound.trans (mul_le_mul_of_nonneg_left (le_of_not_ge large)
      (show 0 ≤ 300 * M by positivity))
    refine ⟨v, Set.mem_insert _ _, p, hp, q, hq, on, off, ?_, ?_⟩
    · linarith only [(abs_le.mp close).2]
    · linarith only [gap, (abs_le.mp close).1]

theorem band_bound (sweep : Threshold L B u) (hM : 0 < M) (hr : 0 < ρ) (v : V) :
    amount L (band B u M ρ v) ≤ (600 * M + 1) * ρ := by
  have order : u v - (300 * M + 1) * ρ ≤ u v + 300 * M * ρ := by
    linarith only [mul_pos hM hr, hr]
  apply (sweep.between order (fun _ _ h => h)).trans
  exact le_of_eq (by ring)

#print axioms Field
#print axioms candidate_width
#print axioms candidate_count
#print axioms locate
#print axioms band_bound

end GNRS.Width
