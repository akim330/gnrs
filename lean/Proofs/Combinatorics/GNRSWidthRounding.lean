import Proofs.Combinatorics.GNRSWidthWindow

/-!
# Forced motion of a refreshed threshold

A station interval with only one surviving row cannot contain a
threshold strictly in its interior. We express the resulting
rounding directly as a lower bound against an arbitrary target
mass. This form also handles any number of earlier refreshes.
-/

noncomputable section
open scoped Classical
namespace GNRS.Width
open Assembly Finset

variable {V : Type*} {L N : Law V} {X Y : Set V} {x y : V} {g : ℝ}

theorem Window.agree {i j : L.Ω} (hi : Window L Y x i) (hj : Window L Y x j)
    (sub : X ⊆ Y) : Set.EqOn (L.bit i) (L.bit j) X := by
  intro y hy
  have iff := (hi y (sub hy)).trans (hj y (sub hy)).symm
  cases a : L.bit i y <;> cases b : L.bit j y <;> simp [a, b] at iff ⊢

theorem slice_pos {b : Bool} {i : L.Ω} (hi : 0 < slice L X x b i) :
    Window L X x i ∧ L.bit i x = b ∧ 0 < L.w i := by
  unfold slice at hi
  split at hi
  · rename_i h
    exact ⟨h.1, h.2, hi⟩
  · exact (lt_irrefl _ hi).elim

theorem exists_slice {b : Bool} (pos : 0 < ∑ i, slice L X x b i) :
    ∃ i, 0 < slice L X x b i := by
  by_contra! h
  exact pos.not_ge (sum_nonpos fun i _ => h i)

/-- A target scalar expressed in mass units, on the interval
`[0,N.mass]`. It need not be the mass of the column about to be
refreshed. -/
structure Target (N : Law V) (X : Set V) (m g : ℝ) : Prop where
  low : g ≤ m
  high : g ≤ N.mass - m
  apart : ∀ y ∈ X, g ≤ |m - N.oneMass y|

variable {m : ℝ}

theorem Target.transfer (target : Target L X m g) (trace : N.AgreeOn L X) :
    Target N X m g := by
  refine ⟨target.low, ?_, ?_⟩
  · rw [trace.mass]
    exact target.high
  · intro y hy
    rw [trace.oneMass hy]
    exact target.apart y hy

theorem Target.gap (target : Target L X m g) (x : V) :
    Gap L X x (g - |L.oneMass x - m|) := by
  refine ⟨?_, ?_, ?_⟩
  · linarith only [target.low, neg_le_abs (L.oneMass x - m)]
  · linarith only [target.high, le_abs_self (L.oneMass x - m)]
  · intro y hy
    have h := abs_sub_le m (L.oneMass x) (L.oneMass y)
    rw [abs_sub_comm m (L.oneMass x)] at h
    linarith only [target.apart y hy, h]

variable [Fintype V]

/-- A positive gap forces two distinct rows above the same pattern. -/
theorem Gap.split (gap : Gap L X x g) (ch : Chain L (insert x X)) (pos : 0 < g) :
    ∃ i j : L.Ω, i ≠ j ∧ Set.EqOn (L.bit i) (L.bit j) X := by
  obtain ⟨i, hi⟩ := exists_slice (pos.trans_le (gap.active ch))
  obtain ⟨j, hj⟩ := exists_slice (pos.trans_le (gap.inactive ch))
  obtain ⟨wi, ei, _⟩ := slice_pos hi
  obtain ⟨wj, ej, _⟩ := slice_pos hj
  refine ⟨i, j, ?_, wi.agree wj (Set.Subset.refl _)⟩
  rintro rfl
  simp [ei] at ej

theorem Bucket.Good.rounded {z : Bucket.Key L X → L.Ω} (h : Bucket.Good L X z)
    (ch : Chain L (insert x X)) (target : Target L X m g) :
    g ≤ |(Bucket.copy L X z).oneMass x - m| := by
  by_contra! lt
  obtain ⟨i, j, ne, eq⟩ :=
    ((target.transfer h.trace).gap x).split (h.chain ch) (sub_pos.mpr lt)
  exact ne (h.unique i j eq)

/-- For a two-column test include the second column when locating
the interval. Both parts of this narrower interval still lie in
one actual resampling bucket. -/
theorem Gap.bucket (gap : Gap L Y x g) (ch : Chain L (insert x Y)) (pos : 0 < g)
    (sub : X ⊆ Y) :
    ∃ k : Bucket.Key L X, ∀ b : Bool, g ≤ ∑ i ∈ Bucket.rows L X k, slice L Y x b i := by
  obtain ⟨j, hj⟩ := exists_slice (pos.trans_le (gap.active ch))
  obtain ⟨wj, _, live⟩ := slice_pos hj
  have hj' : j ∈ Bucket.live L := mem_filter.mpr ⟨mem_univ _, live⟩
  let k : Bucket.Key L X := ⟨_, mem_image_of_mem (Bucket.tag L X) hj'⟩
  refine ⟨k, fun b => ?_⟩
  have eq : (∑ i ∈ Bucket.rows L X k, slice L Y x b i) = ∑ i, slice L Y x b i := by
    apply sum_subset (subset_univ _)
    intro i _ hi
    apply le_antisymm _ (slice_nonneg _ _ _ _ _)
    by_contra! p
    obtain ⟨wi, _, pi⟩ := slice_pos p
    exact hi ((Bucket.mem L X k i).mpr ⟨pi, (Bucket.tag_eq L X i j).mpr (wi.agree wj sub)⟩)
  rw [eq]
  cases b
  · exact gap.inactive ch
  · exact gap.active ch

#print axioms Window.agree
#print axioms slice_pos
#print axioms exists_slice
#print axioms Target
#print axioms Target.transfer
#print axioms Target.gap
#print axioms Gap.split
#print axioms Bucket.Good.rounded
#print axioms Gap.bucket

end GNRS.Width
