import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A finite bound for transporting separation across small intersections

See Research/GNRS.md for the graph construction and its probabilistic inputs.
Here we check the numerical implications, starting with the inequalities at
one retirement. No existence of cut laws or of a graph embedding is assumed
to follow from these inequalities alone.
-/

namespace GNRS

/-- The two thresholds used in the reservation rule. At an eviction test,
`u` is the distance from the nearest vertex to the younger anchor and `v`
is its distance to the older one. A threshold in [u,v) protects the younger
entry. The length `w` is measured *inside the separator*. -/
def Protected (K u v w : ℝ) : Prop :=
  (u ≤ 4 * K * w ∧ 4 * K * w < v) ∨ (u ≤ w / 20 ∧ w / 20 < v)

/-- A length between t/4 and 10D always protects the successor of a distant
anchor. Here s is the initial distance to the chosen separator, t the current
distance, D the distance to the old anchor, and K bounds the launch loss.
The two tests avoid needing any upper bound on the ratio D/t. -/
theorem protected_of_length {K s t D u v w : ℝ} (hK : 1 ≤ K) (hs : 0 ≤ s)
    (far : 200 * K * s < D) (near : u ≤ K * t) (short : u ≤ 2 * s)
    (old : D - s ≤ v) (lo : t / 4 ≤ w) (hi : w ≤ 10 * D) :
    Protected K u v w := by
  have ks : s ≤ K * s := le_mul_of_one_le_left hs hK
  by_cases small : w ≤ 40 * s
  · -- For short lengths, multiplying by 4K reaches the successor.
    left
    have k0 := le_trans zero_le_one hK
    constructor
    · linarith only [near, mul_le_mul_of_nonneg_left lo k0]
    · linarith only [ks, hs, far, old, mul_le_mul_of_nonneg_left small k0]
  · -- For long lengths, division by 20 still clears the entire near side.
    right
    constructor
    · linarith only [short, small]
    · linarith only [hs, ks, far, old, hi]

/-- The distance at which the last younger old reservation retires, capped
at the starting distance s. The empty younger list gives s itself. Lists
keep repeated distances and are ordered by launch time, oldest first. -/
def lastDistance (s : ℝ) : List ℝ → ℝ
  | [] => s
  | r :: rs => min r (lastDistance s rs)

/-- Numerical data used for one old reservation. Its retirement distance
is r, the cap from the younger entries is l, and E is the endpoint cut cost.
K controls launch estimates and G controls the noise estimates.

If r < l, a nearby anchor is tested at the initial separator. For a distant
anchor a successor launched at distance at least l retires at distance t.
When this happens strictly before the old retirement and t exceeds the
endpoint cost, the noise test either bounds t or supplies a separator
length w. Eviction means neither threshold protected the successor.
The graph and probability arguments supplying these data are external. -/
def Retirement (K G E s r l : ℝ) : Prop :=
  r < l → ∃ D : ℝ,
    (D ≤ 200 * K * s → s ≤ G * max E r) ∧
    (200 * K * s < D → ∃ t : ℝ, l ≤ K * max E t ∧
      (r < t → E < t → t ≤ G * max E r ∨
        ∃ u v w : ℝ, u ≤ K * t ∧ u ≤ 2 * s ∧ D - s ≤ v ∧
          t / 4 ≤ w ∧ w ≤ 10 * D ∧ ¬ Protected K u v w))

/-- A successor cannot retire at a substantially larger distance than the
older anchor unless the endpoint cost already accounts for that distance. -/
theorem retirement_bound {K G E s r l : ℝ} (hK : 1 ≤ K) (hG : 1 ≤ G)
    (hE : 0 ≤ E) (hs : 0 ≤ s) (cap : l ≤ s) (step : Retirement K G E s r l) :
    l ≤ K * G * max E r := by
  -- The max also handles coincident retirements and a zero endpoint cost.
  have base : max E r ≤ G * max E r :=
    le_mul_of_one_le_left (le_max_of_le_left hE) hG
  rw [mul_assoc]
  have grow := le_mul_of_one_le_left ((le_max_of_le_left hE).trans base) hK
  by_cases early : r < l
  · obtain ⟨D, close, distant⟩ := step early
    rcases le_or_gt D (200 * K * s) with h | h
    · exact cap.trans ((close h).trans grow)
    obtain ⟨t, start, test⟩ := distant h
    -- If the noise estimate fails, both strict inequalities needed to
    -- invoke the eviction test follow from the same comparison.
    apply start.trans
    apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hK)
    refine max_le ((le_max_left E r).trans base) ?_
    by_contra! large
    obtain cost | ⟨u, v, w, near, short, old, lo, hi, missed⟩ :=
      test (((le_max_right E r).trans base).trans_lt large)
        (((le_max_left E r).trans base).trans_lt large)
    · exact large.not_ge cost
    · exact missed (protected_of_length hK hs h near short old lo hi)
  · exact (le_of_not_gt early).trans (((le_max_right E r).trans base).trans grow)

/-- Only the old reservations present at the starting separator enter
this bound. The induction does not count any later insertions or bags. -/
private theorem list_bound {K G E s : ℝ} (hK : 1 ≤ K) (hG : 1 ≤ G)
    (hE : 0 ≤ E) (hs : 0 ≤ s) (ends : List ℝ)
    (steps : ∀ pre r post, ends = pre ++ r :: post →
      Retirement K G E s r (lastDistance s post)) :
    lastDistance s ends ≤ s ∧ s ≤ (K * G) ^ ends.length * max E (lastDistance s ends) := by
  have unit : 1 ≤ K * G := one_le_mul_of_one_le_of_one_le hK hG
  induction ends with
  | nil => simp [lastDistance]
  | cons r rs ih =>
    -- Removing the oldest entry leaves all younger suffixes unchanged.
    obtain ⟨cap, bound⟩ := ih (fun pre a post eq => steps (r :: pre) a post (by simp [eq]))
    have step := retirement_bound hK hG hE hs cap (steps [] r rs rfl)
    simp only [lastDistance, List.length_cons, pow_succ, mul_assoc ((K * G) ^ rs.length)]
    refine ⟨(min_le_right _ _).trans cap, bound.trans ?_⟩
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg (zero_le_one.trans unit) _)
    -- If the minimum did not decrease, one extra factor is harmless.
    -- Otherwise the retirement estimate pays for the decrease.
    rcases le_total r (lastDistance s rs) with h | h
    · rw [min_eq_left h]
      exact max_le ((le_max_left E r).trans
        (le_mul_of_one_le_left (le_max_of_le_left hE) unit)) step
    · rw [min_eq_right h]
      exact le_mul_of_one_le_left (le_max_of_le_left hE) unit

/-- If the permanent reservation reaches the terminal singleton, its
retirement distance is zero. With at most m old entries this forces
s ≤ (K G)^m E, independently of the depth of the decomposition. -/
theorem separator_bound {K G E s : ℝ} {m : ℕ} (hK : 1 ≤ K) (hG : 1 ≤ G)
    (hE : 0 ≤ E) (hs : 0 ≤ s) (ends : List ℝ) (size : ends.length ≤ m)
    (permanent : 0 ∈ ends)
    (steps : ∀ pre r post, ends = pre ++ r :: post →
      Retirement K G E s r (lastDistance s post)) :
    s ≤ (K * G) ^ m * E := by
  -- A single zero suffices even if several entries last until the endpoint.
  have below : ∀ xs : List ℝ, 0 ∈ xs → lastDistance s xs ≤ 0 := by
    intro xs
    induction xs with
    | nil => simp
    | cons r rs ih =>
      intro mem
      rcases List.mem_cons.mp mem with eq | later
      · exact (min_le_left r _).trans eq.ge
      · exact (min_le_right r _).trans (ih later)
  have bound := (list_bound hK hG hE hs ends steps).2
  rw [max_eq_left ((below ends permanent).trans hE)] at bound
  exact bound.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hK hG) size) hE)

/-- Combine a separator estimate with a common-bag estimate normalized
to be noncontracting on that bag. Here d is the original endpoint
distance, a and b the distances to the bag, E and F the two cut costs,
C the separator loss and B the upper Lipschitz constant of F. The
hypothesis viaBag is the two triangle inequalities through the nearest
bag vertices. This is a lower bound for the sum of the two cut metrics. -/
theorem combine_bounds {d a b E F B C : ℝ} (hB : 0 ≤ B)
    (left : a ≤ C * E) (right : b ≤ C * E)
    (viaBag : d ≤ a + b + (F + B * (a + b))) :
    d ≤ F + 2 * (1 + B) * C * E := by
  have both := add_le_add left right
  linarith only [viaBag, both, mul_le_mul_of_nonneg_left both hB]

end GNRS

#print axioms GNRS.protected_of_length
#print axioms GNRS.retirement_bound
#print axioms GNRS.separator_bound
#print axioms GNRS.combine_bounds
