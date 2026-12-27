import Proofs.Combinatorics.GNRSMarking
import Proofs.Combinatorics.GNRSLocalRows

/-!
# A probability law on bits of a cell

Apply independent marking to the two families of events obtained by
subtracting the reference column of a cut law. They are oppositely
nested on the uphill edges. Use a hit for the increasing family and a
miss for the decreasing one, with probability one half each. The two
symmetric differences partition the original disagreement, proving
(20) of `Research/GNRSChangingLengths.md`.
-/

noncomputable section
namespace GNRS.Marking
open SimpleGraph Assembly Finset Real

variable {V : Type*} {G : SimpleGraph V} {T : Set V} {h : V → ℝ}
  {ι : Type} [Fintype ι] [DecidableEq ι] (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
  (A : V → ι → Bool)

/-- Record a miss as bit one in every column simultaneously. -/
def sample : Law V where
  Ω := ι → Bool
  finite := inferInstance
  w := weight w
  pos := weight_nonneg w hw
  bit s x := miss (A x) s

lemma sample_mass : (sample w hw A).mass = 1 := weight_total w

lemma sample_bounds {x y : V} (hx : mass w (A x) ≤ 1) (hy : mass w (A y) ≤ 1) :
    exp (-2) * diff w (A x) (A y) ≤ (sample w hw A).cost x y ∧
      (sample w hw A).cost x y ≤ diff w (A x) (A y) :=
  miss_bounds w (A x) (A y) hw hx hy

/-- For a nested increasing family, a hit persists on ascent. -/
lemma hit_rises
    (hr : ∀ x ∈ T, ∀ y ∈ T, G.Adj x y → h x < h y →
      ∀ i, A x i = true → A y i = true) :
    (sample w hw A).flipRows.RisesOn G T h := by
  intro x hx y hy e up s
  change (!miss (A x) s) = true → (!miss (A y) s) = true
  have hm := miss_anti _ _ (hr x hx y hy e up) s
  cases h₁ : miss (A x) s <;> cases h₂ : miss (A y) s <;> simp [h₁, h₂] at hm ⊢

/-- For a nested decreasing family, a miss persists on ascent. -/
lemma miss_rises
    (hr : ∀ x ∈ T, ∀ y ∈ T, G.Adj x y → h x < h y →
      ∀ i, A y i = true → A x i = true) :
    (sample w hw A).RisesOn G T h :=
  fun x hx y hy e up s => miss_anti _ _ (hr x hx y hy e up) s

variable (L : Law V) (E : ℝ) (p : V)

/-- Weights in units of the cell scale. -/
def units (i : L.Ω) : ℝ := L.w i / E

lemma units_nonneg (he : 0 < E) (i : L.Ω) : 0 ≤ units L E i :=
  div_nonneg (L.pos i) he.le

/-- Positive and negative changes relative to the reference column. -/
def positive (x : V) (i : L.Ω) : Bool := L.bit i x && !L.bit i p

def negative (x : V) (i : L.Ω) : Bool := L.bit i p && !L.bit i x

/-- The two event masses add up to the disagreement with the reference
point. This controls them separately without any bound on the total mass. -/
lemma split_mass (x : V) :
    mass (units L E) (positive L p x) + mass (units L E) (negative L p x) =
      L.cost x p / E := by
  unfold mass units positive negative Law.cost
  rw [← sum_add_distrib, sum_div]
  apply sum_congr rfl
  intro i _
  cases L.bit i p <;> cases L.bit i x <;> simp

lemma event_bounds (he : 0 < E) {x : V} (hx : L.cost x p ≤ E) :
    mass (units L E) (positive L p x) ≤ 1 ∧ mass (units L E) (negative L p x) ≤ 1 := by
  have h := (split_mass L E p x).le.trans ((div_le_one he).mpr hx)
  have hw := units_nonneg L E he
  exact ⟨(le_add_of_nonneg_right (mass_nonneg _ _ hw)).trans h,
    (le_add_of_nonneg_left (mass_nonneg _ _ hw)).trans h⟩

/-- At each atom exactly one family sees any given disagreement. -/
lemma split_diff (x y : V) :
    diff (units L E) (positive L p x) (positive L p y) +
      diff (units L E) (negative L p x) (negative L p y) = L.cost x y / E := by
  unfold diff units positive negative Law.cost
  rw [← sum_add_distrib, sum_div]
  apply sum_congr rfl
  intro i _
  cases L.bit i p <;> cases L.bit i x <;> cases L.bit i y <;> simp

/-- The common fair mixture on a cell. -/
def marked [DecidableEq L.Ω] (he : 0 < E) : Law V :=
  let up := sample (units L E) (units_nonneg L E he) (positive L p)
  let down := sample (units L E) (units_nonneg L E he) (negative L p)
  (up.flipRows.plus down).scale (1 / 2) (by norm_num)

variable [DecidableEq L.Ω] (he : 0 < E)

/-- The sampled rows form a probability law. -/
lemma marked_mass : (marked L E p he).mass = 1 := by
  have half (M : Law V) (hc : 0 ≤ (1 / 2 : ℝ)) :
      (M.scale (1 / 2) hc).mass = 1 / 2 * M.mass := by
    simp only [Law.mass, Law.scale, mul_sum]
    rfl
  have flip (M : Law V) : M.flipRows.mass = M.mass := rfl
  rw [marked, half, Law.plus_mass, flip, sample_mass, sample_mass]
  norm_num

/-- The same coin is used for every vertex, so monotonicity is
pointwise for every outcome. -/
lemma marked_rises (hr : L.RisesOn G T h) : (marked L E p he).RisesOn G T h := by
  have hp : (sample (units L E) (units_nonneg L E he) (positive L p)).flipRows.RisesOn G T h := by
    apply hit_rises
    intro x hx y hy e up i hi
    simp only [positive, Bool.and_eq_true] at hi ⊢
    exact ⟨hr x hx y hy e up i hi.1, hi.2⟩
  have hn : (sample (units L E) (units_nonneg L E he) (negative L p)).RisesOn G T h := by
    apply miss_rises
    intro x hx y hy e up i hi
    simp only [negative, Bool.and_eq_true] at hi ⊢
    refine ⟨hi.1, ?_⟩
    have hi' := hi.2
    have hxy := hr x hx y hy e up i
    cases h₁ : L.bit i x <;> cases h₂ : L.bit i y <;> simp [h₁, h₂] at hi' hxy ⊢
  intro x hx y hy e up i
  cases i with
  | inl s => exact hp _ hx _ hy e up s
  | inr s => exact hn _ hx _ hy e up s

/-- The two experiments each give their symmetric difference up to
uniform factors, and their weights are both exactly one half. -/
theorem marked_bounds {x y : V} (hx : L.cost x p ≤ E) (hy : L.cost y p ≤ E) :
    exp (-2) / 2 * L.cost x y / E ≤ (marked L E p he).cost x y ∧
      (marked L E p he).cost x y ≤ L.cost x y / E := by
  obtain ⟨hx₁, hx₂⟩ := event_bounds L E p he hx
  obtain ⟨hy₁, hy₂⟩ := event_bounds L E p he hy
  obtain ⟨l₁, u₁⟩ := sample_bounds (units L E) (units_nonneg L E he) (positive L p) hx₁ hy₁
  obtain ⟨l₂, u₂⟩ := sample_bounds (units L E) (units_nonneg L E he) (negative L p) hx₂ hy₂
  rw [marked, Law.scale_cost, Law.plus_cost, Law.flipRows_cost,
    mul_div_assoc, ← split_diff L E p x y]
  have hn := (div_nonneg (L.nonneg x y) he.le)
  rw [← split_diff L E p x y] at hn
  constructor
  · linarith only [l₁, l₂]
  · linarith only [u₁, u₂, hn]

omit [DecidableEq L.Ω] in
/-- Estimate (20), in a form independent of the implementation of the
finite product law. Only the diameter at one reference point is needed. -/
theorem cell_law (hr : L.RisesOn G T h)
    (diam : ∀ x ∈ T, L.cost x p ≤ E) (hE : 0 < E) :
    ∃ M : Law V, M.mass = 1 ∧ M.RisesOn G T h ∧
      ∀ x ∈ T, ∀ y ∈ T, exp (-2) / 2 * L.cost x y / E ≤ M.cost x y ∧
        M.cost x y ≤ L.cost x y / E := by
  classical
  exact ⟨marked L E p hE, marked_mass _ _ _ _, marked_rises _ _ _ _ hr,
    fun _ hx _ hy => marked_bounds L E p hE (diam _ hx) (diam _ hy)⟩

#print axioms sample_mass
#print axioms sample_bounds
#print axioms hit_rises
#print axioms miss_rises
#print axioms units_nonneg
#print axioms split_mass
#print axioms event_bounds
#print axioms split_diff
#print axioms marked_mass
#print axioms marked_rises
#print axioms marked_bounds
#print axioms cell_law

end GNRS.Marking
