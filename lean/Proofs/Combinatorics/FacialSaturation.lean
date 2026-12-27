import Proofs.Combinatorics.CliqueAssembly
import Proofs.Combinatorics.FacialCenter
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Tactic.FinCases

/-!
# Exact distances on one facial triangle

The only embedding input is the one-edge property for arbitrary
nonnegative lengths on a fixed graph. We state it by comparison with
real functions satisfying all edge bounds, avoiding a choice of weighted
shortest-path library. Section 1 of Research/GNRSTriangles.md explains
the external planar input. The exclusion of the rooted minor is explicit.
-/

noncomputable section
namespace GNRS.Facial
open SimpleGraph GNRS.Assembly

variable {V : Type*} {G : SimpleGraph V} {d : V → V → ℝ} {β : ℝ}

/-- The admissible scalar potentials for auxiliary lengths l. Orientation
is harmless on an undirected graph since the bounds use absolute values. -/
def Potential (G : SimpleGraph V) (l : V → V → ℝ) (f : V → ℝ) : Prop :=
  ∀ x y, G.Adj x y → |f x - f y| ≤ l x y

/-- An edge can be made exact with lower factor β. Testing against
all edge-Lipschitz scalars is equivalent to comparing to shortest-path
distance, by using distance to a fixed endpoint as a test function.
The original graph and the value β are fixed before reweighting. -/
def EdgeExact (G : SimpleGraph V) (β : ℝ) : Prop :=
  ∀ (l : V → V → ℝ), (∀ x y, l x y = l y x) → (∀ x y, 0 ≤ l x y) →
    ∀ a b, G.Adj a b → ∃ L : Law V,
      (∀ x y, G.Adj x y → L.cost x y ≤ l x y) ∧
      (∀ f, Potential G l f → ∀ x y, β * (f x - f y) ≤ L.cost x y) ∧
      (∀ f, Potential G l f → f a - f b ≤ L.cost a b)

/-- Distance still to go from a vertex inside the ball of radius r
around a. This is the height on the corresponding tripod arm. -/
def height (d : V → V → ℝ) (a : V) (r : ℝ) (x : V) : ℝ := max (r - d x a) 0

/-- Variation of an arm along a pair. -/
def variation (d : V → V → ℝ) (a : V) (r : ℝ) (x y : V) : ℝ :=
  |height d a r x - height d a r y|

/-- Each auxiliary length forgets the first arm, retains half of
the other two and receives one third of the unallocated length. -/
def omitArm (d : V → V → ℝ) (a b c : V) (r s t : ℝ) (x y : V) : ℝ :=
  (d x y - variation d a r x y) / 3 +
    (variation d b s x y + variation d c t x y) / 6

lemma Geodesic.nonneg (geo : Geodesic G d) (x y : V) : 0 ≤ d x y := by
  linarith only [geo.diag x, geo.tri x y x, geo.sym y x]

/-- Moving the first endpoint changes its distance to a fixed vertex
by at most the distance moved. -/
lemma Geodesic.lip (geo : Geodesic G d) (a x y : V) :
    |d x a - d y a| ≤ d x y := by
  rw [abs_le]
  constructor <;> linarith only [geo.tri x y a, geo.tri y x a, geo.sym x y]

/-- Two arms spend at most the full length, whether the endpoints
are in the same ball or in different balls. -/
private lemma two_variations (geo : Geodesic G d) {a b : V} {r s : ℝ}
    (ab : d a b = r + s) (x y : V) :
    variation d a r x y + variation d b s x y ≤ d x y := by
  have hx : r - d x a + (s - d x b) ≤ 0 := by
    linarith only [geo.tri a x b, geo.sym a x, ab]
  have hy : r - d y a + (s - d y b) ≤ 0 := by
    linarith only [geo.tri a y b, geo.sym a y, ab]
  have hxy : r - d x a + (s - d y b) ≤ d x y := by
    linarith only [geo.tri a x b, geo.tri x y b, geo.sym a x, ab]
  have hyx : r - d y a + (s - d x b) ≤ d x y := by
    linarith only [geo.tri a y b, geo.tri y x b, geo.sym a y, geo.sym x y, ab]
  have arm (z : V) (q : ℝ) : variation d z q x y ≤ d x y := by
    apply (abs_max_sub_max_le_abs _ _ _).trans
    rw [abs_le]
    have both := abs_le.mp (geo.lip z x y)
    constructor <;> linarith only [both.1, both.2]
  have za (v : V) (h : r - d v a ≤ 0) : height d a r v = 0 := max_eq_right h
  have zb (v : V) (h : s - d v b ≤ 0) : height d b s v = 0 := max_eq_right h
  by_cases a0 : height d a r x = 0 ∧ height d a r y = 0
  · simpa [variation, a0.1, a0.2] using
      (show 0 + variation d b s x y ≤ d x y by rw [zero_add]; exact arm b s)
  by_cases b0 : height d b s x = 0 ∧ height d b s y = 0
  · simp only [variation, b0.1, b0.2, sub_zero, abs_zero, add_zero]
    exact arm a r
  -- Both arms occur, hence opposite endpoints support them.
  by_cases ax : 0 < r - d x a
  · have bx := zb x (by linarith only [hx, ax])
    have by' : 0 < s - d y b := lt_of_not_ge fun h => b0 ⟨bx, zb y h⟩
    have ay := za y (by linarith only [hy, by'])
    rw [variation, variation, bx, ay, height, height, max_eq_left ax.le,
      max_eq_left by'.le, sub_zero, zero_sub, abs_neg, abs_of_pos ax, abs_of_pos by']
    exact hxy
  · have ax' := za x (le_of_not_gt ax)
    have ay : 0 < r - d y a := lt_of_not_ge fun h => a0 ⟨ax', za y h⟩
    have by' := zb y (by linarith only [hy, ay])
    have bx : 0 < s - d x b := lt_of_not_ge fun h => b0 ⟨zb x h, by'⟩
    rw [variation, variation, ax', by', height, height, max_eq_left ay.le,
      max_eq_left bx.le, sub_zero, zero_sub, abs_neg, abs_of_pos ay, abs_of_pos bx]
    exact hyx

/-- At each point at most one height can be positive since the three
open terminal balls are pairwise disjoint. -/
private lemma zeros (geo : Geodesic G d) {a b c : V} {r s t : ℝ}
    (ab : d a b = r+s) (ac : d a c = r+t) (bc : d b c = s+t) (x : V) :
    (height d a r x = 0 ∧ height d b s x = 0) ∨
    (height d a r x = 0 ∧ height d c t x = 0) ∨
    (height d b s x = 0 ∧ height d c t x = 0) := by
  have ha := geo.sym a x
  have hb := geo.sym b x
  unfold height
  by_cases ax : r ≤ d x a
  · by_cases bx : s ≤ d x b
    · exact Or.inl ⟨max_eq_right (sub_nonpos.mpr ax), max_eq_right (sub_nonpos.mpr bx)⟩
    · exact Or.inr (Or.inl ⟨max_eq_right (sub_nonpos.mpr ax),
        max_eq_right (by linarith only [bx, bc, hb, geo.tri b x c])⟩)
  · exact Or.inr (Or.inr ⟨max_eq_right (by linarith only [ax, ab, ha, geo.tri a x b]),
      max_eq_right (by linarith only [ax, ac, ha, geo.tri a x c])⟩)

/-- The three open balls have disjoint interiors, so adding the third
variation still costs at most the original distance. -/
theorem arm_budget (geo : Geodesic G d) {a b c : V} {r s t : ℝ}
    (ab : d a b = r+s) (ac : d a c = r+t) (bc : d b c = s+t) (x y : V) :
    variation d a r x y + variation d b s x y + variation d c t x y ≤ d x y := by
  -- One arm is absent at both endpoints. Apply the two-arm bound
  -- to the remaining pair regardless of which arm is missing.
  have zero : variation d a r x y = 0 ∨ variation d b s x y = 0 ∨
      variation d c t x y = 0 := by
    rcases zeros geo ab ac bc x with ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ <;>
      rcases zeros geo ab ac bc y with ⟨h3,h4⟩ | ⟨h3,h4⟩ | ⟨h3,h4⟩ <;>
      simp [variation, h1, h2, h3, h4]
  rcases zero with h | h | h
  · linarith only [h, two_variations geo bc x y]
  · linarith only [h, two_variations geo ac x y]
  · linarith only [h, two_variations geo ab x y]

/-- A scalar witness for distance after collapsing the closed ball about a.
The anchor x is fixed, and the value at x is zero. -/
def quotientProbe (d : V → V → ℝ) (a : V) (r : ℝ) (x z : V) : ℝ :=
  min (d z x) (max (d x a - r) 0 + max (d z a - r) 0)

/-- Variation of the probe fits in the length left after removing the
entire first arm. This avoids unfolding shortest paths in an auxiliary
graph with possibly zero lengths. -/
private lemma probe_upper (geo : Geodesic G d) (a : V) (r : ℝ) (x u v : V) :
    quotientProbe d a r x u - quotientProbe d a r x v ≤ d u v - variation d a r u v := by
  have small (z : V) (h : d z a ≤ r) : quotientProbe d a r x z = max (d x a - r) 0 := by
    unfold quotientProbe
    rw [max_eq_right (sub_nonpos.mpr h), add_zero]
    exact min_eq_right (max_le (by linarith only [h, geo.tri x z a, geo.sym x z])
      (geo.nonneg z x))
  by_cases hu : d u a ≤ r
  · rw [small u hu]
    by_cases hv : d v a ≤ r
    · rw [small v hv, variation, height, height, max_eq_left (sub_nonneg.mpr hu),
        max_eq_left (sub_nonneg.mpr hv), sub_self]
      have h := abs_le.mp (geo.lip a u v)
      have aux : |r - d u a - (r - d v a)| ≤ d u v := by
        rw [abs_le]
        constructor <;> linarith only [h.1,h.2]
      linarith only [aux]
    · have hv' := (lt_of_not_ge hv).le
      rw [variation, height, height, max_eq_left (sub_nonneg.mpr hu),
        max_eq_right (sub_nonpos.mpr hv'), sub_zero, abs_of_nonneg (sub_nonneg.mpr hu)]
      unfold quotientProbe
      rcases le_total (d v x) (max (d x a - r) 0 + max (d v a - r) 0) with h | h
      · rw [min_eq_left h]
        apply sub_le_iff_le_add.mpr
        apply max_le
        · linarith only [geo.tri x v a, geo.tri v u a, geo.sym v u, geo.sym x v]
        · linarith only [geo.nonneg v x, geo.tri v u a, geo.sym v u, hv']
      · rw [min_eq_right h]
        linarith only [le_max_right (d v a - r) 0, geo.tri v u a, geo.sym v u, hv']
  · have hu' := (lt_of_not_ge hu).le
    by_cases hv : d v a ≤ r
    · rw [small v hv, variation, height, height, max_eq_right (sub_nonpos.mpr hu'),
        max_eq_left (sub_nonneg.mpr hv), zero_sub, abs_neg, abs_of_nonneg (sub_nonneg.mpr hv)]
      unfold quotientProbe
      rw [max_eq_left (sub_nonneg.mpr hu')]
      linarith only [min_le_right (d u x) (max (d x a - r) 0 + (d u a - r)), geo.tri u v a]
    · have hv' := (lt_of_not_ge hv).le
      rw [variation, height, height, max_eq_right (sub_nonpos.mpr hu'),
        max_eq_right (sub_nonpos.mpr hv'), sub_zero, abs_zero, sub_zero]
      apply (le_abs_self _).trans
      apply (abs_min_sub_min_le_max _ _ _ _).trans
      refine max_le (geo.lip x u v) ?_
      rw [add_sub_add_left_eq_sub]
      exact (abs_max_sub_max_le_abs _ _ _).trans (by simpa using geo.lip a u v)

/-- Reversing the endpoints leaves the new lengths unchanged. -/
private lemma omit_sym (geo : Geodesic G d) (a b c : V) (r s t : ℝ) (x y : V) :
    omitArm d a b c r s t x y = omitArm d a b c r s t y x := by
  unfold omitArm variation
  rw [geo.sym x y, abs_sub_comm (height d a r x), abs_sub_comm (height d b s x),
    abs_sub_comm (height d c t x)]

/-- Realize the contribution of one omission. The opposite edge is
made exact by the external one-edge hypothesis, which in turn forces
the other two terminal costs. The final inequality is a witness-based
lower bound on *all* pairs, not only the terminal distances. -/
private theorem component (geo : Geodesic G d) (exactEdge : EdgeExact G β)
    {a b c : V} {r s t : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (ab : d a b = r+s) (ac : d a c = r+t) (bc : d b c = s+t)
    (eab : G.Adj a b) (eac : G.Adj a c) (ebc : G.Adj b c) :
    ∃ L : Law V, (∀ x y, G.Adj x y → L.cost x y ≤ omitArm d a b c r s t x y) ∧
      L.cost a b = s/2 ∧ L.cost a c = t/2 ∧ L.cost b c = (s+t)/2 ∧
      ∀ x y, β * (min (d x y) (max (d x a - r) 0 + max (d y a - r) 0) / 3) ≤
        L.cost x y := by
  have bound (x y : V) : (variation d b s x y + variation d c t x y) / 2 ≤
      omitArm d a b c r s t x y := by
    unfold omitArm
    linarith only [arm_budget geo ab ac bc x y]
  have nn (x y : V) : 0 ≤ omitArm d a b c r s t x y :=
    (div_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (by norm_num)).trans (bound x y)
  obtain ⟨L, up, lo, tight⟩ := exactEdge _ (omit_sym geo a b c r s t) nn b c ebc
  -- The signed retained height difference witnesses the full length
  -- between b and c. The halves have been budgeted on every edge.
  let f (z : V) := (height d b s z - height d c t z) / 2
  have pot : Potential G (omitArm d a b c r s t) f := by
    intro x y _
    apply le_trans _ (bound x y)
    unfold f variation
    rw [abs_le]
    constructor <;> linarith only [le_abs_self (height d b s x - height d b s y),
      neg_le_abs (height d b s x - height d b s y),
      le_abs_self (height d c t x - height d c t y),
      neg_le_abs (height d c t x - height d c t y)]
  have inside (z : V) (m : ℝ) (h : 0 ≤ m) : height d z m z = m := by
    rw [height, geo.diag, sub_zero, max_eq_left h]
  have outside (u v : V) (m : ℝ) (h : m ≤ d u v) : height d v m u = 0 :=
    max_eq_right (sub_nonpos.mpr h)
  have aa := inside a r hr
  have bb := inside b s hs
  have cc := inside c t ht
  have aB := outside a b s (by linarith only [ab, hr])
  have aC := outside a c t (by linarith only [ac, hr])
  have bA := outside b a r (by linarith only [ab, hs, geo.sym a b])
  have bC := outside b c t (by linarith only [bc, hs])
  have cA := outside c a r (by linarith only [ac, ht, geo.sym a c])
  have cB := outside c b s (by linarith only [bc, ht, geo.sym b c])
  have forced := tight f pot
  unfold f at forced
  rw [bb, bC, cB, cc] at forced
  have uab := up a b eab
  have uac := up a c eac
  simp only [omitArm, variation, ab, ac, aa, bb, cc, aB, aC, bA, bC, cA, cB,
    sub_zero, zero_sub, abs_neg, abs_zero, abs_of_nonneg hr, abs_of_nonneg hs,
    abs_of_nonneg ht] at uab uac
  have via := L.triangle b a c
  rw [L.symm b a] at via
  refine ⟨L, up, ?_, ?_, ?_, ?_⟩
  · linarith only [forced, uab, uac, via]
  · linarith only [forced, uab, uac, via]
  · linarith only [forced, uab, uac, via]
  · intro x y
    let probe (z : V) := quotientProbe d a r y z / 3
    have hp : Potential G (omitArm d a b c r s t) probe := by
      intro u v _
      have extra := add_nonneg (show 0 ≤ variation d b s u v from abs_nonneg _)
        (show 0 ≤ variation d c t u v from abs_nonneg _)
      have rev := probe_upper geo a r y v u
      rw [geo.sym v u, variation, abs_sub_comm] at rev
      change quotientProbe d a r y v - quotientProbe d a r y u ≤
        d u v - variation d a r u v at rev
      unfold probe omitArm
      rw [abs_le]
      constructor <;> linarith only [probe_upper geo a r y u v, rev, extra]
    have h := lo probe hp x y
    have yy : quotientProbe d a r y y = 0 := by
      unfold quotientProbe
      rw [geo.diag, min_eq_left (add_nonneg (le_max_right _ _) (le_max_right _ _))]
    unfold probe at h
    rw [yy, zero_div, sub_zero, quotientProbe, add_comm (max (d y a - r) 0)] at h
    exact h

variable [Finite V]

/-- An upper bound on edges gives the same upper bound on all pairs.
A counterexample of minimal distance to its second vertex would have
a strictly shorter counterexample after one shortest-path step. -/
lemma edge_upper (geo : Geodesic G d) (L : Law V)
    (edges : ∀ u v, G.Adj u v → L.cost u v ≤ d u v) (x y : V) :
    L.cost x y ≤ d x y := by
  by_contra! h
  let bad : Set V := {u | d u y < L.cost u y}
  obtain ⟨u, hu, least⟩ := Set.exists_min_image bad (fun u => d u y)
    (Set.toFinite _) ⟨x, h⟩
  change d u y < L.cost u y at hu
  have ne : u ≠ y := by
    intro eq
    rw [eq, geo.diag, Law.cost_self] at hu
    exact lt_irrefl _ hu
  obtain ⟨v, adj, lt, eq⟩ := geo.step u y ne
  have smaller : v ∈ bad := by
    change d v y < L.cost v y
    linarith only [hu, eq, L.triangle u v y, edges u v adj]
  exact lt.not_ge (least v smaller)

/-- The three omitted-arm estimates survive even if a triangle has
many centers. An independent scalar law can then handle the pairs
where all three estimates are weak. -/
theorem arm_estimates (geo : Geodesic G d) (exactEdge : EdgeExact G β)
    (t : Fin 3 → V) (clique : ∀ i j, i ≠ j → G.Adj (t i) (t j)) :
    ∃ (L : Law V) (rad : Fin 3 → ℝ),
      (∀ i j, i ≠ j → d (t i) (t j) = rad i + rad j) ∧
      (∀ x y, L.cost x y ≤ d x y) ∧
      (∀ i x y, β * (min (d x y)
        (max (d x (t i) - rad i) 0 + max (d y (t i) - rad i) 0) / 3) ≤ L.cost x y) ∧
      ∀ i j, L.cost (t i) (t j) = d (t i) (t j) := by
  let a := t 0
  let b := t 1
  let c := t 2
  -- The three nonnegative tripod radii are determined by the metric.
  let r := (d a b + d a c - d b c) / 2
  let s := (d a b + d b c - d a c) / 2
  let u := (d a c + d b c - d a b) / 2
  have hr : 0 ≤ r := by unfold r; linarith only [geo.tri b a c, geo.sym a b]
  have hs : 0 ≤ s := by unfold s; linarith only [geo.tri a b c]
  have hu : 0 ≤ u := by unfold u; linarith only [geo.tri a c b, geo.sym b c]
  have ab : d a b = r+s := by unfold r s; ring
  have ac : d a c = r+u := by unfold r u; ring
  have bc : d b c = s+u := by unfold s u; ring
  have ba : d b a = s+r := by rw [geo.sym, ab, add_comm]
  have ca : d c a = u+r := by rw [geo.sym, ac, add_comm]
  have cb : d c b = u+s := by rw [geo.sym, bc, add_comm]
  have eab : G.Adj a b := clique 0 1 (by decide)
  have eac : G.Adj a c := clique 0 2 (by decide)
  have ebc : G.Adj b c := clique 1 2 (by decide)
  obtain ⟨A, upperA, aAB, aAC, aBC, lowA⟩ :=
    component geo exactEdge hr hs hu ab ac bc eab eac ebc
  obtain ⟨B, upperB, bBC, bBA, bCA, lowB⟩ :=
    component geo exactEdge hs hu hr bc ba ca ebc eab.symm eac.symm
  obtain ⟨C, upperC, cCA, cCB, cAB, lowC⟩ :=
    component geo exactEdge hu hr hs ca cb ab eac.symm ebc.symm eab
  let L := (A.plus B).plus C
  have total (x y : V) : L.cost x y = A.cost x y + B.cost x y + C.cost x y := by
    simp [L]
  have upper : ∀ x y, L.cost x y ≤ d x y := by
    apply edge_upper geo
    intro x y edge
    rw [total]
    refine (add_le_add (add_le_add (upperA x y edge) (upperB x y edge))
      (upperC x y edge)).trans ?_
    unfold omitArm
    exact le_of_eq (by ring)
  have lab : L.cost a b = d a b := by
    rw [total, aAB, B.symm a b, bBA, cAB, ab]
    ring
  have lac : L.cost a c = d a c := by
    rw [total, aAC, B.symm a c, bCA, C.symm a c, cCA, ac]
    ring
  have lbc : L.cost b c = d b c := by
    rw [total, aBC, bBC, C.symm b c, cCB, bc]
    ring
  let rad (i : Fin 3) := if i = 0 then r else if i = 1 then s else u
  have radii : ∀ i j, i ≠ j → d (t i) (t j) = rad i + rad j := by
    intro i j ne
    fin_cases i <;> fin_cases j <;> first
      | exact (ne rfl).elim
      | exact ab
      | exact ac
      | exact ba
      | exact bc
      | exact ca
      | exact cb
  refine ⟨L, rad, radii, upper, ?_, ?_⟩
  · intro i x y
    have nn (M : Law V) : 0 ≤ M.cost x y := by
      unfold Law.cost
      exact Finset.sum_nonneg fun j _ => by split; exact le_rfl; exact M.pos j
    rw [total]
    fin_cases i
    · exact (lowA x y).trans (by linarith only [nn B, nn C])
    · exact (lowB x y).trans (by linarith only [nn A, nn C])
    · exact (lowC x y).trans (by linarith only [nn A, nn B])
  · intro i j
    have lba : L.cost b a = d b a := by rw [L.symm, lab, geo.sym]
    have lca : L.cost c a = d c a := by rw [L.symm, lac, geo.sym]
    have lcb : L.cost c b = d c b := by rw [L.symm, lbc, geo.sym]
    fin_cases i <;> fin_cases j <;> first
      | exact lab
      | exact lac
      | exact lbc
      | exact lba
      | exact lca
      | exact lcb
      | rw [Law.cost_self, geo.diag]

/-- A rooted minor obstruction and a uniform one-edge result imply
simultaneous exactness of the three terminal distances with lower
factor β/12. The only graph hypotheses are listed explicitly. The
terminals are indexed so that the witness from the center argument
can choose the correct summand for each tested pair. -/
theorem saturate (geo : Geodesic G d) (exactEdge : EdgeExact G β) (hb : 0 ≤ β)
    (t : Fin 3 → V) (clique : ∀ i j, i ≠ j → G.Adj (t i) (t j))
    (exclude : ¬ Fork G t) :
    ∃ L : Law V, (∀ x y, β / 12 * d x y ≤ L.cost x y ∧ L.cost x y ≤ d x y) ∧
      ∀ i j, L.cost (t i) (t j) = d (t i) (t j) := by
  obtain ⟨L,rad,radii,upper,lower,tight⟩ := arm_estimates geo exactEdge t clique
  refine ⟨L, fun x y => ⟨?_, upper x y⟩, tight⟩
  obtain ⟨i, hi⟩ := excess geo t rad radii exclude x y
  have witness : β/12 * d x y ≤ β *
      (min (d x y) (max (d x (t i) - rad i) 0 + max (d y (t i) - rad i) 0) / 3) := by
    rw [show β/12 * d x y = β * (d x y / 4 / 3) by ring]
    apply mul_le_mul_of_nonneg_left _ hb
    exact div_le_div_of_nonneg_right (le_min (by linarith only [geo.nonneg x y]) hi)
      (by norm_num)
  exact witness.trans (lower i x y)

end GNRS.Facial

#print axioms GNRS.Facial.Geodesic.nonneg
#print axioms GNRS.Facial.Geodesic.lip
#print axioms GNRS.Facial.arm_budget
#print axioms GNRS.Facial.edge_upper
#print axioms GNRS.Facial.arm_estimates
#print axioms GNRS.Facial.saturate
