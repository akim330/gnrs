import Proofs.Combinatorics.GNRSColumnSeparationDamage

/-!
# Clipping tests at one planar scale

These statements use the scale units and parameter values in the pinned
`scale-setup.tex`. In `main-packing.tex` the main frontier extension either
gives a uniform separation or forces a descending path. We use an
approximate minimizing frontier point, which avoids any compactness
requirement on the frontier. For secondary clipping, the branch estimates
at admitted seeds and the margins at the boundaries are independent of
the number of competing groups. See `secondary.tex`, lines 24–173.
-/

noncomputable section
namespace GNRS.Column.Separation
open MeasureTheory Set Packing
open scoped symmDiff

variable {X Ω : Type*} [PseudoMetricSpace X] [MeasurableSpace Ω] {μ : Measure Ω}

/-- Frontier extension with the constant cap as an explicit competitor.
An empty frontier simply gives the cap. -/
def extension (s : X → ℝ) (front : Set X) (center : ℝ) (w : X) : ℝ :=
  sInf (insert (center + 1)
    ((fun z => s z + (1 - 1 / 10^26) * dist w z) '' front))

/-- The main field of a kept cell. Here f is its interpolated extension
and h is the height shield, including its random offset. -/
def mainClip (old f h : ℝ) := max old (min (f - 4 / 10^27) h)

/-- If the main update does not raise the field by more than two errors,
then a frontier point is almost optimally downhill. The distance word
hypothesis is geometric. All of its visits lie on a shortest route. -/
theorem main_descent (E : X → X → Prop) (s : X → ℝ) (front : Set X) (w : X)
    {center f h : ℝ} (near : s w ≤ center + 1 / 100)
    (plateau : center + 2 ≤ h)
    (interp : extension s front center w - 1 / 10^27 ≤ f)
    (padded : ∀ z ∈ front, 1 / 100000 ≤ dist w z ∧ dist w z ≤ 1 / 100)
    (geodesic : ∀ z ∈ front, Word E (fun v => dist w v + dist v z ≤ dist w z) w z)
    (small : mainClip (s w) f h ≤ s w + 2 / 10^27) :
    Descent E s w := by
  have hf : f - 4 / 10^27 ≤ s w + 2 / 10^27 := by
    have hmin := (max_le_iff.mp small).2
    exact (min_le_iff.mp hmin).resolve_right (by linarith only [near, plateau])
  have cheap : extension s front center w < s w + 8 / 10^27 := by
    linarith only [interp, hf]
  by_contra no
  refine cheap.not_ge (le_csInf (insert_nonempty _ _) ?_)
  rintro v (he | ⟨z,hz,rfl⟩)
  · change v = center + 1 at he
    linarith only [near, he]
  obtain ⟨lo,hi⟩ := padded z hz
  by_contra! low
  exact no ⟨z,lo,by linarith only [hi],by linarith only [hi,low],geodesic z hz⟩

/-- Keep the designated endpoint's cell and suppress the partner's.
If the old fields pass the cutoff, a raise by more than twice the cutoff
separates the pair. Scaling by κ converts this directly to label mass. -/
theorem main_gain (C : Chart μ) (H K offset : ℝ) {κ a b f h : ℝ}
    (hk : 0 ≤ κ) (cut : b ≤ a + 1 / 10^27)
    (raise : a + 2 / 10^27 < mainClip a f h) :
    let S := C.region H (offset + κ * mainClip a f h) ∆ C.region K (offset + κ * b)
    μ S ≠ ⊤ ∧ κ / 10^27 ≤ μ.real S := by
  apply field_mass
  right
  exact le_trans (by linarith only [mul_le_mul_of_nonneg_left cut hk,
    mul_le_mul_of_nonneg_left raise.le hk]) (le_abs_self _)

/-- Broad-cell and interpolation bounds imply the uniform movement
bound independently of the shield. -/
theorem main_size {a c f : ℝ} (h : ℝ) (near : c ≤ a + 1 / 100)
    (cap : f ≤ c + 1 + 1 / 10^27) :
    0 ≤ mainClip a f h - a ∧ mainClip a f h - a ≤ 1 + 1 / 100 := by
  refine ⟨sub_nonneg.mpr (le_max_left ..), sub_le_iff_le_add.mpr (max_le ?_ ?_)⟩
  · linarith
  · exact (min_le_left _ _).trans (by linarith)

/-- Spatial clipping shared by both chart types. For ordered charts the
support term is disabled. In ordinary charts its purpose is to make the
proposal strictly inactive at decreasing boundaries. -/
def proposal (ordinary : Bool) (c q h L α : ℝ) : ℝ :=
  let shallow := c + 5 / 10^10 - q
  let supported := c + 5 / 10^10 + 4 * (L - c) + α
  min h (if ordinary then min shallow supported else shallow)

/-- At a radius-R boundary either the admission test provides a margin,
or the support term in an ordinary chart provides it. -/
theorem secondary_boundary (ordinary : Bool) {c q h L α a : ℝ}
    (interp : 9 / 10^9 - 1 / 10^11 ≤ q) (noise : α ≤ 1 / 10^11)
    (supported : ordinary = true → L ≤ a)
    (admitted : ordinary = false → c - 65 / 10^10 ≤ a) :
    proposal ordinary c q h L α ≤ a - 199 / 10^11 := by
  apply (min_le_right ..).trans
  cases ordinary with
  | false => simp only [Bool.false_eq_true, ↓reduceIte]; linarith only [interp,admitted rfl]
  | true =>
    simp only [↓reduceIte]
    rcases le_total (c - 65 / 10^10) a with high | low
    · exact (min_le_left ..).trans (by linarith only [interp,high])
    · exact (min_le_right ..).trans (by linarith only [noise,supported rfl,low])

/-- At a kept admitted seed each branch clears a margin of 0.04R. -/
theorem secondary_raise (ordinary : Bool) {c q h L α a : ℝ}
    (interp : q ≤ 1 / 10^11) (noise : 0 ≤ α) (plateau : c + 2 ≤ h)
    (supported : ordinary = true → c - 10 / 10^14 ≤ L)
    (variation : a ≤ c + 60 / 10^14) :
    a + 4 / 10^10 ≤ proposal ordinary c q h L α := by
  refine le_min (by linarith only [plateau,variation]) ?_
  have shallow : a + 4 / 10^10 ≤ c + 5 / 10^10 - q := by linarith only [interp,variation]
  cases ordinary with
  | false => exact shallow
  | true => exact le_min shallow (by linarith only [noise,supported rfl,variation])

/-- A successful isolated update leaves the other endpoint unchanged.
One can use no-change mode if the old field already gives the gain. -/
theorem secondary_gain (C : Chart μ) (H K offset : ℝ) {κ a b new : ℝ}
    (hk : 0 ≤ κ) (raise : a + 4 / 10^10 ≤ new) :
    ∃ p ∈ ({a,new} : Set ℝ),
      let S := C.region H (offset + κ * p) ∆ C.region K (offset + κ * b)
      μ S ≠ ⊤ ∧ κ / 10^10 ≤ μ.real S := by
  rcases le_total (a + 1 / 10^10) b with h | h
  · refine ⟨a, by simp, field_mass _ _ _ _ _ (.inr ?_)⟩
    exact le_trans (by linarith only [mul_le_mul_of_nonneg_left h hk]) (neg_le_abs _)
  · refine ⟨new, by simp, field_mass _ _ _ _ _ (.inr ?_)⟩
    exact le_trans (by linarith only [mul_le_mul_of_nonneg_left h hk,
      mul_le_mul_of_nonneg_left raise hk,hk]) (le_abs_self _)

#print axioms main_descent
#print axioms main_gain
#print axioms main_size
#print axioms secondary_boundary
#print axioms secondary_raise
#print axioms secondary_gain

end GNRS.Column.Separation
