import Proofs.Combinatorics.GNRSWidthPayment

/-!
# Paying for an active group by a negative distance sweep

Choose an active point of least mean level in the group. Every
inactive point above it is an inversion. The closest anchor of
such an inactive point determines the fee, while the largest
tilted inactive level gives the threshold interval. These two
witnesses need not coincide.
-/

noncomputable section
open scoped Classical
namespace GNRS.Width
open Assembly Finset

variable {V : Type*} {B A : Set V} {π : V → V} {D : V → V → ℝ}
  {f u : V → ℝ} {p q v w : V} {F : (V → Bool) → ℝ}
  {L N : Law V} {a η : ℝ} {b c : V → Bool}

/-- The mean prefix containing all ties with the specified point. -/
def prefixAt (f : V → ℝ) (p : V) (q : V) : Bool := decide (f p ≤ f q)

theorem prefix_nested (B : Set V) (f : V → ℝ) (p : V) : Law.Nested B f (prefixAt f p) :=
  fun _ _ _ _ le h => decide_eq_true ((of_decide_eq_true h).trans le)

/-- Inactive points of the prefix that prevent it from covering
the active group at zero cost. -/
def blockers (B : Set V) (f : V → ℝ) (p : V) (b : V → Bool) : Set V :=
  {q | q ∈ B ∧ f p ≤ f q ∧ b q = false}

theorem Narrow.block (narrow : Narrow B π D f u η) (he : 0 < η)
    (small : 2 * η ≤ a) (old : Law.Nested B u b) (hp : p ∈ B)
    (anc : π p = v) (on : b p = true) (hq : q ∈ blockers B f p b) :
    0 < D v (π q) ∧ tilt π D f a v q ≤ f p - a * D v (π q) / 2 := by
  obtain ⟨hq, le, off⟩ := hq
  have lt : u q < u p := by
    by_contra! ge
    have hit := old _ hp _ hq ge on
    simp [off] at hit
  have e := narrow _ hp _ hq le lt
  rw [anc] at e
  have hd : 0 < D v (π q) :=
    pos_of_mul_pos_right ((sub_pos.mpr lt).trans_le e.1) he.le
  refine ⟨hd, ?_⟩
  unfold tilt
  linarith only [e.2, mul_le_mul_of_nonneg_right small hd.le]

variable [Fintype V]

/-- Charge the one difficult case of the group estimate. -/
theorem group_blocked (res : Residual B f F) (narrow : Narrow B π D f u η)
    (ha : 0 < a) (he : 0 < η) (small : 2 * η ≤ a) (diag : D v v = 0)
    (old : Law.Nested B u b) (new : Threshold N B (tilt π D f a v))
    (hp : p ∈ B) (anc : π p = v) (on : b p = true)
    (least : ∀ z ∈ B, π z = v → b z = true → f p ≤ f z)
    (some : (blockers B f p b).Nonempty) :
    ∃ q ∈ B, ∃ c, F c ≤ fee B π D f a F N v (π q) b ∧ Covers B π v b c := by
  obtain ⟨q, hq, near⟩ := Set.exists_min_image _ (fun q => D v (π q)) (Set.toFinite _) some
  obtain ⟨t, ht, high⟩ := Set.exists_max_image _ (tilt π D f a v) (Set.toFinite _) some
  have hd := (narrow.block he small old hp anc on hq).1
  have htlt := (narrow.block he small old hp anc on ht).2
  have top : tilt π D f a v p = f p := by simp [tilt, anc, diag]
  have rise : a * D v (π q) / 2 ≤ tilt π D f a v p - tilt π D f a v t := by
    linarith only [top, htlt, mul_le_mul_of_nonneg_left (near t ht) ha.le]
  have order : tilt π D f a v t ≤ tilt π D f a v p := by
    linarith only [rise, mul_pos ha hd]
  have wide := rise.trans_eq (new.interval hp ht.1 order).symm
  refine ⟨q, hq.1, payment res ha hd wide ?_⟩
  rintro i pos ⟨yes, no⟩
  have exclude (z : V) (hz : z ∈ blockers B f p b) : N.bit i z = false := by
    cases hit : N.bit i z
    · rfl
    · have bad := new.nested i pos z hz.1 t ht.1 (high z hz) hit
      simp [no] at bad
  refine ⟨⟨p, hp, q, hq.1, anc, rfl, hq.2.1, on, hq.2.2, yes, exclude _ hq⟩,
    prefixAt f p ⊓ N.bit i, ?_, res.cap (prefix_nested _ _ _)⟩
  constructor
  · intro z hz active
    have two : prefixAt f p z = true ∧ N.bit i z = true :=
      inf_eq_top_iff.mp active
    have hits := And.intro (of_decide_eq_true two.1) two.2
    cases bz : b z
    · have bad := exclude z ⟨hz, hits.1, bz⟩
      exact (Bool.false_ne_true (bad.symm.trans hits.2)).elim
    · rfl
  · intro z hz ez bz
    have le := least z hz ez bz
    have lt : tilt π D f a v p ≤ tilt π D f a v z := by simpa [tilt, anc, ez] using le
    have active := new.nested i pos p hp z hz lt yes
    simp [prefixAt, le, active]

/-- Either the group has a free covering prefix, or a payment
from a single minimizing anchor suffices. -/
theorem group_cover (res : Residual B f F) (narrow : Narrow B π D f u η)
    (ha : 0 < a) (he : 0 < η) (small : 2 * η ≤ a) (diag : D v v = 0)
    (dist : ∀ w, 0 ≤ D v w) (pin : ∀ z ∈ B, π z ∈ A)
    (old : Law.Nested B u b) (new : Threshold N B (tilt π D f a v)) :
    ∃ c, F c ≤ ∑ w ∈ A.toFinset, fee B π D f a F N v w b ∧ Covers B π v b c := by
  have nn (w) (_ : w ∈ A.toFinset) := fee_nonneg res ha (dist w) π N b
  let S := {p | p ∈ B ∧ π p = v ∧ b p = true}
  by_cases live : S.Nonempty
  · obtain ⟨p, ⟨hp, anc, on⟩, first⟩ := Set.exists_min_image S f (Set.toFinite _) live
    have least (z) (hz : z ∈ B) (ez : π z = v) (bz : b z = true) : f p ≤ f z :=
      first z ⟨hz, ez, bz⟩
    by_cases some : (blockers B f p b).Nonempty
    · obtain ⟨q, hq, c, bound, cover⟩ :=
        group_blocked res narrow ha he small diag old new hp anc on least some
      exact ⟨c, bound.trans (single_le_sum nn (Set.mem_toFinset.mpr (pin q hq))), cover⟩
    · refine ⟨prefixAt f p, (res.zero _ (prefix_nested _ _ _)).trans_le (sum_nonneg nn), ?_, ?_⟩
      · intro z hz yes
        cases bz : b z
        · exact (some ⟨z, hz, of_decide_eq_true yes, bz⟩).elim
        · rfl
      · exact fun z hz ez bz => decide_eq_true (least z hz ez bz)
  · refine ⟨fun _ => false, (res.zero (fun _ => false) (fun _ _ _ _ _ e => e)).trans_le (sum_nonneg nn), ?_, ?_⟩
    · intro _ _ e
      cases e
    · exact fun z hz ez bz => (live ⟨z, hz, ez, bz⟩).elim

#print axioms prefix_nested
#print axioms Narrow.block
#print axioms group_blocked
#print axioms group_cover

end GNRS.Width
