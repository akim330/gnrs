import Proofs.Combinatorics.GNRSAssemblyRefreshPair

/-!
# The frozen continuation on a branch

After fixing a preparation, a signed index frozen through retirement
undergoes only interval redraws. Compose the transition matrices explicitly
and use them to extend an arbitrary parent-side law. This constructs the
conditional continuation in `lem:refresh` without assuming independence
between the incoming threshold and any earlier bit. Intermediate thresholds
are summed out, so the resulting law describes the joint marginal of old
bits and the terminal bag.
-/

noncomputable section
namespace GNRS.Assembly.Refresh
open Finset

namespace Grid

variable (g : Grid)

/-- Conditional transition from the incoming atom t to u at one station. -/
def step (P : Finset ℝ) (t u : ℝ) : ℝ :=
  draw g.atoms g.w (pattern P) (pattern P t) u

/-- Transition probabilities from t to the outgoing atom u after the
chronological station list L, integrating all intermediate draws. -/
def walk : List (Finset ℝ) → ℝ → ℝ → ℝ
  | [], t, u => if t = u then 1 else 0
  | P :: L, t, u => ∑ s ∈ g.atoms, g.step P t s * walk L s u

theorem walk_nonneg (L : List (Finset ℝ)) (t : ℝ) (u : ℝ) :
    0 ≤ g.walk L t u := by
  induction L generalizing t with
  | nil => simp only [walk]; split <;> simp
  | cons P L ih =>
    rw [walk]
    exact sum_nonneg fun s hs => mul_nonneg (draw_nonneg g.pos hs) (ih s)

theorem walk_sum (L : List (Finset ℝ)) {t : ℝ} (ht : t ∈ g.atoms) :
    ∑ u ∈ g.atoms, g.walk L t u = 1 := by
  induction L generalizing t with
  | nil => simp [walk, ht]
  | cons P L ih =>
    simp only [walk]
    rw [sum_comm]
    refine Eq.trans ?_ (draw_sum (tag := pattern P) (mass_pos g.pos ht))
    exact sum_congr rfl fun s hs => by rw [← mul_sum, ih hs, mul_one]; rfl

/-- Each endpoint atom again has its original mass. -/
theorem walk_conserved (L : List (Finset ℝ)) {u : ℝ} (hu : u ∈ g.atoms) :
    ∑ t ∈ g.atoms, g.w t * g.walk L t u = g.w u := by
  induction L with
  | nil => simp [walk, mul_ite, hu]
  | cons P L ih =>
    simp only [walk, mul_sum, ← mul_assoc]
    rw [sum_comm]
    refine Eq.trans ?_ ih
    refine sum_congr rfl fun s hs => ?_
    rw [← sum_mul]
    exact congrArg (· * g.walk L s u)
      (transport (src := pattern P) (tag := pattern P) g.pos (fun _ => rfl) hs)

/-- Pushing the active bit through the actual finite transition matrix
gives precisely the backwards interval averages. -/
theorem walk_bit (L : List (Finset ℝ)) (v : ℝ) {t : ℝ} (ht : t ∈ g.atoms) :
    ∑ u ∈ g.atoms, g.walk L t u * bit v u = g.backwards L v t := by
  induction L generalizing t with
  | nil => simp [walk, backwards, ite_mul, ht]
  | cons P L ih =>
    simp only [walk, sum_mul, mul_assoc]
    rw [sum_comm]
    change _ = g.average P (g.backwards L v) t
    exact sum_congr rfl fun s hs => by rw [← mul_sum, ih hs]; rfl

end Grid

/-- The parent law μ may remember arbitrary history in its row index.
Each row supplies the threshold before the first interval redraw, an
itinerary of station levels and a scalar for each terminal vertex.
All terminal bits on a row use a common outgoing threshold. -/
structure Branch {V : Type*} (μ : Law V) (g : Grid) (W : Type*) where
  /-- Incoming threshold, possibly dependent on all old bits. -/
  θ : μ.Ω → g.atoms
  /-- Ordered station levels, starting at the test and including retirement. -/
  stations : μ.Ω → List (Finset ℝ)
  /-- Terminal levels of the scalar. -/
  level : μ.Ω → W → ℝ

namespace Branch

variable {V W : Type*} {μ : Law V} {g : Grid} (B : Branch μ g W)

/-- Joint parent and terminal law with intermediate thresholds summed out. -/
def law : Law (V ⊕ W) where
  Ω := μ.Ω × g.atoms
  finite := inferInstance
  w iu := μ.w iu.1 * g.walk (B.stations iu.1) (B.θ iu.1) iu.2
  pos iu := mul_nonneg (μ.pos iu.1) (g.walk_nonneg _ _ _)
  bit iu := Sum.elim (μ.bit iu.1) (fun z => decide (iu.2.val < B.level iu.1 z))

/-- Keep exactly the rows over S. -/
def lift (S : Finset μ.Ω) : Finset B.law.Ω := S ×ˢ (univ : Finset g.atoms)

/-- Every original row retains its full weight even when the station
list depends on the row. -/
lemma old_mass (S : Finset μ.Ω) :
    ∑ j ∈ B.lift S, B.law.w j = ∑ i ∈ S, μ.w i := by
  simp only [lift, law]
  rw [sum_product]
  refine sum_congr rfl fun i _ => ?_
  change (∑ u : g.atoms, μ.w i * g.walk (B.stations i) (B.θ i) u) = _
  rw [← mul_sum, sum_coe_sort, g.walk_sum _ (B.θ i).property, mul_one]

/-- The probability of terminal activity, integrated over any given set
of parent rows, uses the actual backwards averages on those rows. -/
lemma active (S : Finset μ.Ω) (z : W) :
    (∑ j ∈ B.lift S, if B.law.bit j (.inr z) then B.law.w j else 0) =
      ∑ i ∈ S, μ.w i * g.backwards (B.stations i) (B.level i z) (B.θ i) := by
  simp only [lift, law]
  rw [sum_product]
  refine sum_congr rfl fun i _ => ?_
  rw [← g.walk_bit _ _ (B.θ i).property, mul_sum]
  refine Eq.trans ?_ (sum_coe_sort g.atoms
    (fun u => μ.w i * (g.walk (B.stations i) (B.θ i) u * bit (B.level i z) u)))
  refine sum_congr rfl fun u _ => ?_
  simp [bit, mul_ite]

/-- Remember the incoming atom after extending the law. -/
def incoming (j : B.law.Ω) : ℝ := B.θ j.1

private lemma lift_at (S : Finset μ.Ω) (t : ℝ) :
    (B.lift S).filter (fun j => B.incoming j = t) =
      B.lift (S.filter fun i => (B.θ i : ℝ) = t) := by
  simp only [lift, incoming, law]
  ext j
  erw [mem_filter]
  simp

private lemma lift_bit (S : Finset μ.Ω) (y : V) (b : Bool) :
    (B.lift S).filter (fun j => B.law.bit j (.inl y) = b) =
      B.lift (S.filter fun i => μ.bit i y = b) := by
  simp only [lift, law]
  ext j
  erw [mem_filter]
  simp

/-- On the rows with this frozen itinerary and terminal value,
the conditional probability at z depends only on the incoming atom.
This conclusion holds even after revealing any chosen old bit y. -/
theorem conditional (S : Finset μ.Ω) (L : List (Finset ℝ)) (y : V) (z : W) (v t : ℝ)
    (hL : ∀ i ∈ S, B.stations i = L) (hv : ∀ i ∈ S, B.level i z = v) :
    Conditional B.law (.inl y) (.inr z) ((B.lift S).filter fun j => B.incoming j = t)
      (g.backwards L v t) := by
  rw [B.lift_at]
  intro b
  rw [B.lift_bit, B.active, B.old_mass, sum_mul]
  refine sum_congr rfl fun i hi => ?_
  obtain ⟨hiS, he⟩ := mem_filter.mp (mem_filter.mp hi).1
  rw [hL i hiS, hv i hiS, he]

/-- A collection S of incoming rows carrying one signed index, of
threshold marginal `dt / (2 N)`, retains that marginal after any
fixed list of station refreshes. -/
theorem terminal_mass (N : ℕ) (S : Finset μ.Ω) (L : List (Finset ℝ))
    (hL : ∀ i ∈ S, B.stations i = L)
    (hm : ∀ t ∈ g.atoms, 2 * (N : ℝ) * (∑ i ∈ S with (B.θ i : ℝ) = t, μ.w i) = g.w t)
    (u : g.atoms) :
    2 * (N : ℝ) * ∑ i ∈ S, B.law.w (i, u) = g.w u := by
  have hθ (i) (_ : i ∈ S) : (B.θ i : ℝ) ∈ g.atoms := (B.θ i).property
  rw [← sum_fiberwise_of_maps_to hθ, mul_sum]
  refine Eq.trans ?_ (g.walk_conserved L u.property)
  refine sum_congr rfl fun t ht => ?_
  rw [← hm t ht, mul_assoc (2 * (N : ℝ)), sum_mul]
  apply congrArg (2 * (N : ℝ) * ·)
  refine sum_congr rfl fun i hi => ?_
  obtain ⟨hiS, he⟩ := mem_filter.mp hi
  change μ.w i * g.walk (B.stations i) (B.θ i) u = _
  rw [hL i hiS, he]

/-- The frozen-index estimate for the explicit branch law. The only
distributional input is the incoming signed-index marginal. The
continuation probabilities are constructed from the station list,
including when retirement occurs immediately. -/
theorem frozen (N : ℕ) (S : Finset μ.Ω) (P : Finset ℝ) (L : List (Finset ℝ))
    (y : V) (z : W) (v : ℝ) (hP : ∀ b ∈ P, g.Realizes b) (hv : g.Realizes v)
    (hL : ∀ i ∈ S, B.stations i = P :: L) (hz : ∀ i ∈ S, B.level i z = v)
    (hm : ∀ t ∈ g.atoms, 2 * (N : ℝ) * (∑ i ∈ S with (B.θ i : ℝ) = t, μ.w i) = g.w t) :
    ∃ b ∈ insert (-g.M) (insert g.M P),
      |v - b| ≤ 2 * (N : ℝ) * B.law.cost (.inl y) (.inr z) := by
  refine frozen_law B.law (.inl y) (.inr z) g P L hv hP N (B.lift S) B.incoming
    (fun j _ => (B.θ j.1).property) ?_ (fun t _ => B.conditional S _ y z v t hL hz)
  intro t ht
  rw [B.lift_at, B.old_mass, hm t ht]

end Branch

#print axioms Grid.walk_nonneg
#print axioms Grid.walk_sum
#print axioms Grid.walk_conserved
#print axioms Grid.walk_bit
#print axioms Branch.law
#print axioms Branch.old_mass
#print axioms Branch.active
#print axioms Branch.conditional
#print axioms Branch.terminal_mass
#print axioms Branch.frozen

end GNRS.Assembly.Refresh
