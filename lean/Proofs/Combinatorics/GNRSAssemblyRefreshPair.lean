import Proofs.Combinatorics.GNRSAssemblyRefresh

/-!
# Updating the two free indices at a station

This proves the equality of oriented traces used in §7 and in the first
redraw of §8 of `Papers/gnrs-article.tex`. Work separately for each sign.
The induction uses Mathlib's `Finset.induction_on_min_value` with the
outgoing average as key. A new least vertex changes only the all-one
pattern of the smaller station. This works with ties and empty stations.
-/

noncomputable section
namespace GNRS.Assembly.Refresh
open Finset

variable {V : Type*} [DecidableEq V]

/-- The full oriented trace of a threshold row on a station P. -/
def row (P : Finset V) (f : V → ℝ) (t : ℝ) : Finset V := P.filter (t < f ·)

/-- Moving the mass below the new least level from P to `insert x P`
changes the weight of a given pattern S by this factor times that mass. -/
private def changeAt (P S : Finset V) (x : V) : ℝ :=
  (if insert x P = S then 1 else 0) - (if P = S then 1 else 0)

private lemma mass_insert_min (g : Grid) {P : Finset V} (S : Finset V) {x : V}
    {f : V → ℝ} (hx : g.Realizes (f x)) (hmin : ∀ y ∈ P, f x ≤ f y) :
    mass g.atoms g.w (row (insert x P) f) S =
      mass g.atoms g.w (row P f) S + changeAt P S x * (g.M + f x) := by
  unfold Grid.Realizes at hx
  rw [← hx, mul_sum]
  simp only [mass, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  by_cases h : t < f x
  · -- Every old vertex is also above the threshold.
    have hP : row P f t = P := filter_true_of_mem fun y hy => h.trans_le (hmin y hy)
    have hI : row (insert x P) f t = insert x P := by
      unfold row at *
      rw [filter_insert, ite_eq_left h, hP]
    rw [hI, hP, bit, ite_eq_left h, changeAt]
    split_ifs <;> ring
  · -- Above the new level even the pattern itself is unchanged.
    simp [row, filter_insert, bit, h]
    rfl

/-- Two scalar sweeps ordered by a common weak order have no strict
inversion. This condition allows either sweep to refine the other's
ties. The new pair takes their average at every station vertex. -/
structure Update (P : Finset V) (f u m n : V → ℝ) : Prop where
  /-- Any strict increase of the first is weakly increasing in the second. -/
  ordered : ∀ x ∈ P, ∀ y ∈ P, f x < f y → u x ≤ u y
  /-- The fresh noise vanishes on the station for both outgoing slots. -/
  agree : ∀ x ∈ P, m x = n x
  /-- The shared value is the arithmetic mean. -/
  mean : ∀ x ∈ P, f x + u x = 2 * m x

namespace Update

variable {P : Finset V} {f u m n : V → ℝ}

omit [DecidableEq V] in
/-- A least vertex in the average is simultaneously least for both
inputs, even when several vertices minimize the average. -/
lemma least (h : Update P f u m n) {x y : V} (hx : x ∈ P) (hy : y ∈ P)
    (hle : m x ≤ m y) : f x ≤ f y ∧ u x ≤ u y := by
  have he := h.mean x hx
  have he' := h.mean y hy
  constructor
  · by_contra! hn
    linarith [h.ordered y hy x hx hn]
  · by_contra! hn
    have : f y ≤ f x := le_of_not_gt fun hlt => hn.not_ge (h.ordered x hx y hy hlt)
    linarith

/-- Exact summed trace for each oriented pattern, before any
normalization. Only the station values have to occur in the grid. -/
theorem trace (g : Grid) (h : Update P f u m n)
    (hf : ∀ x ∈ P, g.Realizes (f x)) (hu : ∀ x ∈ P, g.Realizes (u x))
    (hm : ∀ x ∈ P, g.Realizes (m x)) (S : Finset V) :
    mass g.atoms g.w (row P f) S + mass g.atoms g.w (row P u) S =
    mass g.atoms g.w (row P m) S + mass g.atoms g.w (row P n) S := by
  have same : row P n = row P m := by
    funext t
    exact filter_congr fun x hx => by rw [h.agree x hx]
  rw [same]
  clear same
  induction P using Finset.induction_on_min_value m with
  | empty => simp [mass, row]
  | insert x P _ hmin ih =>
    have hx : x ∈ insert x P := mem_insert_self ..
    have sub : P ⊆ insert x P := subset_insert ..
    have h' : Update P f u m n :=
      ⟨fun a ha b hb => h.ordered a (sub ha) b (sub hb),
        fun a ha => h.agree a (sub ha), fun a ha => h.mean a (sub ha)⟩
    have hl (y : V) (hy : y ∈ P) := h.least hx (sub hy) (hmin y hy)
    rw [mass_insert_min g S (hf x hx) (fun y hy => (hl y hy).1),
      mass_insert_min g S (hu x hx) (fun y hy => (hl y hy).2),
      mass_insert_min g S (hm x hx) hmin]
    have hsmall := ih h' (fun a ha => hf a (sub ha)) (fun a ha => hu a (sub ha))
      (fun a ha => hm a (sub ha))
    linarith only [hsmall, congrArg (fun r => changeAt P S x * r) (h.mean x hx)]

omit [DecidableEq V] in
/-- Specialization to the scalar lists of §7. For a fixed sign ε the
ordered pair is replaced by its mean plus and minus the fresh noise.
The sign is a parameter, never averaged across a redraw. -/
theorem signed (P : Finset V) (h F G noise : V → ℝ) (ε L : ℝ)
    (ho : ∀ x ∈ P, ∀ y ∈ P, h x + ε * F x / L < h y + ε * F y / L →
      h x + ε * G x / L ≤ h y + ε * G y / L)
    (hz : ∀ x ∈ P, noise x = 0) :
    Update P (fun x => h x + ε * F x / L) (fun x => h x + ε * G x / L)
      (fun x => h x + ε * ((F x + G x) / 2 + noise x) / L)
      (fun x => h x + ε * ((F x + G x) / 2 - noise x) / L) := by
  refine ⟨ho, fun x hx => ?_, fun x hx => ?_⟩
  · simp [hz x hx]
  · rw [hz x hx]
    ring

end Update

/-- A finite Markov kernel conserving the specified weights and
transporting the old observations to the new ones. -/
structure Redraw {I K : Type*} (S : Finset I) (w : I → ℝ)
    (src dst : I → K) (p : I → I → ℝ) : Prop where
  /-- Probabilities are nonnegative on the support. -/
  nonneg : ∀ i ∈ S, ∀ j ∈ S, 0 ≤ p i j
  /-- Each incoming row has a probability distribution. -/
  normalized : ∀ i ∈ S, ∑ j ∈ S, p i j = 1
  /-- Every reachable transition preserves the observations. -/
  agree : ∀ i ∈ S, ∀ j ∈ S, p i j ≠ 0 → dst j = src i
  /-- The outgoing marginal is the original finite measure. -/
  conserved : ∀ j ∈ S, ∑ i ∈ S, w i * p i j = w j

/-- Conditional sampling on patterns realizes a redraw whenever both
weighted tables assign the same mass to every pattern. -/
theorem redraw {I K : Type*} [DecidableEq K] {S : Finset I} {w : I → ℝ}
    {src dst : I → K} (hw : ∀ i ∈ S, 0 < w i)
    (ht : ∀ c, mass S w src c = mass S w dst c) :
    Redraw S w src dst (fun i => draw S w dst (src i)) := by
  refine ⟨fun _ _ _ hj => draw_nonneg hw hj, ?_,
    fun _ _ _ _ hp => draw_support hp, fun _ hj => transport hw ht hj⟩
  intro i hi
  apply draw_sum
  rw [← ht]
  exact mass_pos hw hi

namespace Grid

variable (g : Grid)

omit [DecidableEq V] in
/-- Membership of a vertex in a sweep is equivalent to membership of
its value in the station pattern used by the interval refresh. -/
lemma same_row {P : Finset V} {f : V → ℝ} {t u : ℝ}
    (he : pattern (P.image f) t = pattern (P.image f) u) :
    row P f t = row P f u := by
  refine filter_congr fun x hx => ?_
  have h := congrArg (fun T => f x ∈ T) he
  simpa [pattern, mem_image_of_mem f hx] using h

omit [DecidableEq V] in
/-- Second operation of §8. Keep the index and sign and sample the
threshold from the interval with the same station pattern. -/
theorem interval_redraw (P : Finset V) (f : V → ℝ) :
    Redraw g.atoms g.w (row P f) (row P f)
      (fun t => draw g.atoms g.w (pattern (P.image f)) (pattern (P.image f) t)) := by
  have h := redraw (src := pattern (P.image f)) (dst := pattern (P.image f))
    g.pos (fun _ => rfl)
  exact ⟨h.nonneg, h.normalized,
    fun t ht u hu hp => same_row (h.agree t ht u hu hp), h.conserved⟩

/-- One index from the selected pair and a threshold atom. The other
indices and the sign stay outside this sample space. -/
def pair : Finset (Bool × ℝ) := univ ×ˢ g.atoms

/-- Unnormalized counting measure on the two indices times interval
length. -/
def pairWeight (i : Bool × ℝ) : ℝ := g.w i.2

/-- On either index observe only the station bits, so that the index
itself can be redrawn. -/
def observe (P : Finset V) (f u : V → ℝ) (i : Bool × ℝ) : Finset V :=
  row P (if i.1 then f else u) i.2

lemma pair_mass (P S : Finset V) (f u : V → ℝ) :
    mass g.pair g.pairWeight (observe P f u) S =
      mass g.atoms g.w (row P f) S + mass g.atoms g.w (row P u) S := by
  rw [mass, sum_filter, pair, sum_product, Fintype.sum_bool]
  simp [mass, sum_filter, observe, pairWeight]

/-- First operation of §8, with exact conditional resampling for one
fixed sign on the two selected indices. In particular the two-index
station trace equality required for this operation follows from the
order and vanishing-noise conditions. -/
theorem pair_redraw {P : Finset V} {f u m n : V → ℝ} (h : Update P f u m n)
    (hf : ∀ x ∈ P, g.Realizes (f x)) (hu : ∀ x ∈ P, g.Realizes (u x))
    (hm : ∀ x ∈ P, g.Realizes (m x)) :
    Redraw g.pair g.pairWeight (observe P f u) (observe P m n)
      (fun i => draw g.pair g.pairWeight (observe P m n) (observe P f u i)) := by
  apply redraw
  · exact fun i hi => g.pos i.2 (mem_product.mp hi).2
  intro S
  rw [g.pair_mass, g.pair_mass]
  exact h.trace g hf hu hm S

end Grid

#print axioms Update.least
#print axioms Update.trace
#print axioms Update.signed
#print axioms redraw
#print axioms Grid.same_row
#print axioms Grid.interval_redraw
#print axioms Grid.pair_mass
#print axioms Grid.pair_redraw

end GNRS.Assembly.Refresh
