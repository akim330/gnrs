import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Finite cut gluing over cliques of order at most three

We work directly with finite sums of cut metrics. Repeating a vertex in
a triple handles edge and singleton intersections. Orienting a cut at
the first vertex leaves just two bits to couple. No strictly positive
pattern probabilities or exponential sample size bounds are needed.
See Research/GNRSTriangles.md for the geometric applications.
-/

noncomputable section
namespace GNRS.Assembly

/-- A finite cut measure on a common vertex type. Values away from the
current piece are immaterial. Nothing requires the mass to be one. -/
structure Law (V : Type*) where
  /-- Sample indices need not be distinct cuts. -/
  Ω : Type
  /-- Finite samples allow us to work with ordinary sums throughout. -/
  finite : Fintype Ω
  /-- Weight assigned to each binary labeling. -/
  w : Ω → ℝ
  /-- Signed combinations would not define cut distances. -/
  pos : ∀ i, 0 ≤ w i
  /-- One simultaneous labeling of the vertices for each sample. -/
  bit : Ω → V → Bool

attribute [instance] Law.finite

variable {V : Type*}

namespace Law

/-- Total weight, including constant labelings. -/
def mass (L : Law V) : ℝ := ∑ i, L.w i

/-- Separation mass is the finite ℓ₁ distance between the columns of
the labeling table after each row is weighted. -/
def cost (L : Law V) (x y : V) : ℝ :=
  ∑ i, if L.bit i x = L.bit i y then 0 else L.w i

lemma mass_nonneg (L : Law V) : 0 ≤ L.mass := Finset.sum_nonneg fun i _ => L.pos i

@[simp] lemma cost_self (L : Law V) (x : V) : L.cost x x = 0 := by simp [cost]

lemma symm (L : Law V) (x y : V) : L.cost x y = L.cost y x := by
  simp only [cost, eq_comm]

lemma triangle (L : Law V) (x y z : V) : L.cost x z ≤ L.cost x y + L.cost y z := by
  unfold cost
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases xy : L.bit i x = L.bit i y
  · simp [xy]
  by_cases yz : L.bit i y = L.bit i z
  · simp [← yz]
  rw [ite_eq_right xy, ite_eq_right yz]
  split <;> linarith [L.pos i]

/-- Put measures on disjoint sets of rows, adding their distances. -/
def plus (L M : Law V) : Law V where
  Ω := L.Ω ⊕ M.Ω
  finite := inferInstance
  w := Sum.elim L.w M.w
  pos := by
    rintro (i | i)
    · exact L.pos i
    · exact M.pos i
  bit := Sum.elim L.bit M.bit

/-- Rescale every cut by the same nonnegative constant. -/
def scale (L : Law V) (a : ℝ) (ha : 0 ≤ a) : Law V where
  Ω := L.Ω
  finite := L.finite
  w i := a * L.w i
  pos i := mul_nonneg ha (L.pos i)
  bit := L.bit

/-- A single constant row provides padding and costs nothing. -/
def blank (a : ℝ) (ha : 0 ≤ a) : Law V where
  Ω := Unit
  finite := inferInstance
  w _ := a
  pos _ := ha
  bit _ _ := false

@[simp] lemma plus_cost (L M : Law V) (x y : V) :
    (L.plus M).cost x y = L.cost x y + M.cost x y := by
  change (∑ i : L.Ω ⊕ M.Ω, if Sum.elim L.bit M.bit i x = Sum.elim L.bit M.bit i y
    then 0 else Sum.elim L.w M.w i) = _
  rw [Fintype.sum_sum_type]
  rfl

@[simp] lemma scale_cost (L : Law V) (a : ℝ) (ha : 0 ≤ a) (x y : V) :
    (L.scale a ha).cost x y = a * L.cost x y := by
  simp [cost, scale, Finset.mul_sum, mul_ite]; rfl

@[simp] lemma blank_cost (a : ℝ) (ha : 0 ≤ a) (x y : V) :
    (blank a ha : Law V).cost x y = 0 := by simp [cost, blank]

@[simp] lemma plus_mass (L M : Law V) :
    (L.plus M).mass = L.mass + M.mass := by
  change (∑ i : L.Ω ⊕ M.Ω, Sum.elim L.w M.w i) = _
  rw [Fintype.sum_sum_type]
  rfl

@[simp] lemma blank_mass (a : ℝ) (ha : 0 ≤ a) : (blank a ha : Law V).mass = a := by
  change (∑ _i : Unit, a) = _
  simp

/-- Orient each row so its label at a is false. Complementing a whole
row preserves every disagreement on that row. -/
def orient (L : Law V) (a : V) : Law V where
  Ω := L.Ω
  finite := L.finite
  w := L.w
  pos := L.pos
  bit i x := L.bit i a ^^ L.bit i x

@[simp] lemma orient_cost (L : Law V) (a x y : V) :
    (L.orient a).cost x y = L.cost x y := by
  unfold cost
  refine Finset.sum_congr rfl fun i _ => ?_
  change (if (L.bit i a ^^ L.bit i x) = (L.bit i a ^^ L.bit i y) then (0:ℝ) else L.w i) = _
  rcases Bool.eq_false_or_eq_true (L.bit i a) with h | h <;> simp [h]

@[simp] lemma orient_mass (L : Law V) (a : V) : (L.orient a).mass = L.mass := rfl

/-- Once the first vertex is fixed the other two bits index the four
possible unoriented splits, including the constant split. -/
def row (L : Law V) (b c : V) (i : L.Ω) : Bool × Bool := (L.bit i b, L.bit i c)

/-- Weight of a single pattern on the interface. -/
def weight (L : Law V) (b c : V) (p : Bool × Bool) : ℝ :=
  ∑ i, if L.row b c i = p then L.w i else 0

/-- After orientation, the three edge costs and total mass determine the
four pattern weights. The identity is verified one sample at a time. -/
private lemma twice_weight (L : Law V) (a b c : V) (p : Bool × Bool) :
    2 * (L.orient a).weight b c p =
      match p with
      | (false,false) => 2 * L.mass - L.cost a b - L.cost a c - L.cost b c
      | (false,true) => L.cost a c + L.cost b c - L.cost a b
      | (true,false) => L.cost a b + L.cost b c - L.cost a c
      | (true,true) => L.cost a b + L.cost a c - L.cost b c := by
  rcases p with ⟨p,q⟩
  cases p <;> cases q <;>
    simp only [weight, row, orient, mass, cost, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib] <;>
    refine Finset.sum_congr rfl fun i _ => ?_ <;>
    rcases Bool.eq_false_or_eq_true (L.bit i a) with ha | ha <;>
    rcases Bool.eq_false_or_eq_true (L.bit i b) with hb | hb <;>
    rcases Bool.eq_false_or_eq_true (L.bit i c) with hc | hc <;>
    simp [ha, hb, hc] <;> ring

/-- Record the three equalities actually needed at a join. -/
def agrees (L M : Law V) (a b c : V) : Prop :=
  L.cost a b = M.cost a b ∧ L.cost a c = M.cost a c ∧ L.cost b c = M.cost b c

/-- The distance-to-pattern conversion uses no assumption that all
vertices of the triple are distinct. -/
theorem trace_eq (L M : Law V) (a b c : V) (hm : L.mass = M.mass)
    (h : L.agrees M a b c) :
    (L.orient a).weight b c = (M.orient a).weight b c := by
  funext p
  apply mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
  rw [twice_weight, twice_weight, hm, h.1, h.2.1, h.2.2]

/-- Each sample weight is bounded by the mass of its own pattern, even
if the pattern mass vanishes. -/
private theorem row_bound (L : Law V) (b c : V) (i : L.Ω) :
    L.w i ≤ L.weight b c (L.row b c i) := by
  let f (j : L.Ω) := if L.row b c j = L.row b c i then L.w j else 0
  have hn (j : L.Ω) (_ : j ∈ Finset.univ) : 0 ≤ f j := by
    unfold f
    split
    · exact L.pos j
    · exact le_rfl
  simpa only [weight, f, ↓reduceIte] using Finset.single_le_sum hn (Finset.mem_univ i)

/-- Couple only equal patterns. The denominator is the common mass on
this row. For a pattern of mass zero every contributing weight is zero. -/
private def joint (L M : Law V) (b c : V) (i : L.Ω) (j : M.Ω) : ℝ :=
  if M.row b c j = L.row b c i then
    L.w i * M.w j / L.weight b c (L.row b c i) else 0

private lemma joint_pos (L M : Law V) (b c : V) (i : L.Ω) (j : M.Ω) :
    0 ≤ L.joint M b c i j := by
  unfold joint
  split
  · exact div_nonneg (mul_nonneg (L.pos i) (M.pos j)) ((L.pos i).trans (L.row_bound b c i))
  · exact le_rfl

/-- Summing over the other sample recovers every original row weight,
not just the total mass on an overlap. -/
private lemma joint_sum (L M : Law V) (b c : V) (eq : L.weight b c = M.weight b c)
    (i : L.Ω) : ∑ j, L.joint M b c i j = L.w i := by
  let p := L.row b c i
  calc
    _ = L.w i * M.weight b c p / L.weight b c p := by
      unfold weight
      rw [Finset.mul_sum, div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [joint, p, weight, mul_ite, ite_mul, div_eq_mul_inv]
    _ = L.w i := by
      rw [← eq]
      by_cases zero : L.weight b c p = 0
      · have vanish : L.w i = 0 := le_antisymm ((L.row_bound b c i).trans_eq zero) (L.pos i)
        simp [vanish]
      · exact mul_div_cancel_right₀ _ zero

/-- Symmetry of the matching rule supplies the other marginal. -/
private lemma joint_symm (L M : Law V) (b c : V) (eq : L.weight b c = M.weight b c)
    (i : L.Ω) (j : M.Ω) : L.joint M b c i j = M.joint L b c j i := by
  by_cases h : M.row b c j = L.row b c i
  · simp [joint, h, eq, mul_comm]
  · simp [joint, h, Ne.symm h]

/-- Use the left labeling on X and the right labeling elsewhere. Only
pairs of samples with the same interface pattern carry positive weight. -/
private def sew (L M : Law V) (b c : V) (X : Set V) [DecidablePred (· ∈ X)] : Law V where
  Ω := L.Ω × M.Ω
  finite := inferInstance
  w ij := L.joint M b c ij.1 ij.2
  pos ij := L.joint_pos M b c ij.1 ij.2
  bit ij x := if x ∈ X then L.bit ij.1 x else M.bit ij.2 x

/-- Equal marginal pattern weights suffice for gluing whenever the samples
are already oriented and matching patterns force agreement on X ∩ Y. -/
private theorem sew_cost (L M : Law V) (b c : V) (X Y : Set V) [DecidablePred (· ∈ X)]
    (eq : L.weight b c = M.weight b c)
    (agree : ∀ i j, M.row b c j = L.row b c i →
      ∀ x ∈ X, x ∈ Y → L.bit i x = M.bit j x) :
    (∀ x ∈ X, ∀ y ∈ X, (L.sew M b c X).cost x y = L.cost x y) ∧
    (∀ x ∈ Y, ∀ y ∈ Y, (L.sew M b c X).cost x y = M.cost x y) := by
  -- Expand costs on the product space before splitting into marginals.
  let label (ij : L.Ω × M.Ω) (x : V) := if x ∈ X then L.bit ij.1 x else M.bit ij.2 x
  have expand (x y : V) : (L.sew M b c X).cost x y =
      ∑ ij : L.Ω × M.Ω, if label ij x = label ij y then 0 else L.joint M b c ij.1 ij.2 := rfl
  constructor
  · intro x hx y hy
    rw [expand, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : L.bit i x = L.bit i y <;> simp [label, hx, hy, h, joint_sum L M b c eq]
  · intro x hx y hy
    rw [expand, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun j _ => ?_
    -- Replacing both labels by right labels is valid on the support.
    -- Off the support both contributions are zero.
    calc
      _ = ∑ i, if M.bit j x = M.bit j y then 0 else M.joint L b c j i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← joint_symm L M b c eq]
        by_cases matchRow : M.row b c j = L.row b c i
        · have same (z : V) (hz : z ∈ Y) : label (i,j) z = M.bit j z := by
            by_cases h : z ∈ X
            · exact (ite_eq_left h).trans (agree i j matchRow z h hz)
            · exact ite_eq_right h
          rw [same x hx, same y hy]
        · simp [joint, matchRow]
      _ = _ := by
        by_cases h : M.bit j x = M.bit j y <;> simp [h, joint_sum M L b c eq.symm]

/-- Glue arbitrary finite laws with matching distances on a triple.
The pieces may have different total masses. Constants adjust the mass
and orientation removes the ambiguity of complementing a cut. -/
theorem glue (L M : Law V) (a b c : V) (X Y : Set V)
    (overlap : ∀ x ∈ X, x ∈ Y → x = a ∨ x = b ∨ x = c)
    (matchCost : L.agrees M a b c) :
    ∃ N : Law V, (∀ x ∈ X, ∀ y ∈ X, N.cost x y = L.cost x y) ∧
      (∀ x ∈ Y, ∀ y ∈ Y, N.cost x y = M.cost x y) := by
  classical
  -- Add the other total mass on each side to avoid subtracting weights.
  let P := L.plus (blank M.mass M.mass_nonneg)
  let Q := M.plus (blank L.mass L.mass_nonneg)
  have eq := trace_eq P Q a b c (by simp [P, Q, add_comm])
    (by simpa [agrees, P, Q] using matchCost)
  refine ⟨(P.orient a).sew (Q.orient a) b c X, ?_⟩
  have coincide (i : (P.orient a).Ω) (j : (Q.orient a).Ω)
      (h : (Q.orient a).row b c j = (P.orient a).row b c i)
      (x : V) (hx : x ∈ X) (hy : x ∈ Y) :
      (P.orient a).bit i x = (Q.orient a).bit j x := by
    rcases overlap x hx hy with rfl | rfl | rfl
    · simp [orient]
    · exact congrArg Prod.fst h.symm
    · exact congrArg Prod.snd h.symm
  have both := sew_cost (P.orient a) (Q.orient a) b c X Y eq coincide
  exact ⟨fun x hx y hy => (both.1 x hx y hy).trans (by simp [P]),
    fun x hx y hy => (both.2 x hx y hy).trans (by simp [Q])⟩

end Law
/-- A clique of order one or two is written by repeating vertices.
We use sets so agreement on all its pairs is independent of this choice. -/
def triple (a b c : V) : Set V := {x | x = a ∨ x = b ∨ x = c}

/-- Both Lipschitz bounds on every pair of a specified vertex set. -/
def Bounds (d : V → V → ℝ) (k : ℝ) (S : Set V) (L : Law V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, k * d x y ≤ L.cost x y ∧ L.cost x y ≤ d x y

/-- Equality of cut distances restricted to a vertex set. -/
def Same (S : Set V) (L M : Law V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, L.cost x y = M.cost x y

/-- A single piece must realize every admissible incoming law up to
equality of distances. For up to three vertices this suffices to glue.
At the top level use the empty set for the incoming interface. -/
def Extends (d : V → V → ℝ) (k : ℝ) (R S : Set V) : Prop :=
  ∀ T : Law V, Bounds d k S T → ∃ L : Law V, Bounds d k R L ∧ Same S L T

/-- A finite rooted assembly in the ambient metric d. Its indices are
the union X, its root piece R and the prescribed incoming interface S.
An attachment joins the root piece of a finished child subtree Y to
the current root piece. The running intersection condition is expressed
by the two inclusions of the shared triple and the overlap condition.
The shortest-path condition through the triple supplies a cost upper
bound for pairs with endpoints on opposite sides.

E is a separate cut law normalized to dominate distance to the joining
clique from the child side. The exterior comparison also applies to
vertices added later on the parent side. No bound is imposed on the
number of pieces, children, or vertices in any piece. -/
inductive Tree (d : V → V → ℝ) (k : ℝ) (E : Law V) :
    Set V → Set V → Set V → Prop where
  /-- A leaf has a local extension result at its input. -/
  | piece {R S : Set V} (inside : S ⊆ R) (localLaw : Extends d k R S) :
      Tree d k E R R S
  /-- At a join, the two input trees already have their own local
  extension data. Only the right tree receives the new triple. -/
  | attach {X Y R R' S : Set V} (a b c : V)
      (left : Tree d k E X R S) (right : Tree d k E Y R' (triple a b c))
      (inside : triple a b c ⊆ R)
      (overlap : ∀ x ∈ X, x ∈ Y → x ∈ triple a b c)
      (route : ∀ x ∈ X, ∀ y ∈ Y, ∃ z ∈ triple a b c, d x y = d x z + d z y)
      (side : ∀ y ∈ Y, ∀ x ∉ Y, ∃ z ∈ triple a b c, d y z ≤ E.cost y x) :
      Tree d k E (X ∪ Y) R S

variable {d : V → V → ℝ} {k : ℝ} {E : Law V} {X R S : Set V}

/-- Every incoming vertex is in the root piece and every root vertex
is in the assembled region. -/
lemma Tree.nested (tree : Tree d k E X R S) : S ⊆ R ∧ R ⊆ X := by
  induction tree with
  | piece inside _ => exact ⟨inside, Set.Subset.rfl⟩
  | attach _ _ _ _ _ _ _ _ _ ih _ =>
    exact ⟨ih.1, fun _ h => Or.inl (ih.2 h)⟩

/-- Moving an endpoint to the root toward any exterior point costs at
most the separator comparison. Use the first edge out of the root
on that branch, independently of how many other levels it contains. -/
lemma Tree.to_root (tree : Tree d k E X R S) (diag : ∀ x, d x x = 0)
    (x : V) (hx : x ∈ X) (y : V) (hy : y ∉ X) :
    ∃ z ∈ R, d x z ≤ E.cost x y := by
  induction tree with
  | piece _ _ =>
    refine ⟨x, hx, ?_⟩
    rw [diag]
    unfold Law.cost
    exact Finset.sum_nonneg fun i _ => by split; exact le_rfl; exact E.pos i
  | attach _ _ _ _ _ inside _ _ side ih _ =>
    rcases hx with hx | hx
    · exact ih hx (fun h => hy (Or.inl h))
    · obtain ⟨z, hz, le⟩ := side x hx y (fun h => hy (Or.inr h))
      exact ⟨z, inside hz, le⟩

/-- The induction preserves nonexpansion globally, both bounds at the
root, and the final lower inequality with the *same* correction at
every depth. We retain the separate law E until after the last join. -/
structure Realizes (d : V → V → ℝ) (k : ℝ) (E : Law V) (X R S : Set V)
    (T L : Law V) : Prop where
  /-- Output keeps the requested distances at the input. -/
  agree : Same S L T
  /-- Root distances are admissible inputs to additional children. -/
  root : Bounds d k R L
  /-- The glued law alone is nonexpanding. -/
  upper : ∀ x ∈ X, ∀ y ∈ X, L.cost x y ≤ d x y
  /-- The one global correction suffices for all earlier and new pairs. -/
  lower : ∀ x ∈ X, ∀ y ∈ X, k * d x y ≤ L.cost x y + 2 * (1 + k) * E.cost x y

/-- A pointwise bridge through the root, using the two bounds on the
law, the two separator comparisons and the ambient triangle inequality. -/
private theorem bridge (hk : 0 ≤ k) (L : Law V) (x y u v : V)
    (ambient : d x y ≤ d x u + d u v + d y v)
    (nearX : d x u ≤ E.cost x y) (nearY : d y v ≤ E.cost x y)
    (upperX : L.cost u x ≤ d x u) (upperY : L.cost y v ≤ d y v)
    (localLower : k * d u v ≤ L.cost u v) :
    k * d x y ≤ L.cost x y + 2 * (1 + k) * E.cost x y := by
  have two := add_le_add nearX nearY
  linarith only [mul_le_mul_of_nonneg_left ambient hk, mul_le_mul_of_nonneg_left two hk,
    nearX, nearY, upperX, upperY, localLower, L.triangle u x v, L.triangle x y v]

/-- A finite rooted tree of local extension problems has a simultaneous
solution with depth-independent correction, given one separator law E. -/
theorem assemble (tree : Tree d k E X R S) (hk : 0 ≤ k)
    (diag : ∀ x, d x x = 0) (sym : ∀ x y, d x y = d y x)
    (tri : ∀ x y z, d x z ≤ d x y + d y z)
    (T : Law V) (ht : Bounds d k S T) :
    ∃ L : Law V, Realizes d k E X R S T L := by
  induction tree generalizing T with
  | piece _ localLaw =>
    obtain ⟨L, hl, same⟩ := localLaw T ht
    refine ⟨L, same, hl, fun x hx y hy => (hl x hx y hy).2, ?_⟩
    intro x hx y hy
    have nonneg : 0 ≤ E.cost x y := by
      unfold Law.cost
      exact Finset.sum_nonneg fun i _ => by split; exact le_rfl; exact E.pos i
    exact (hl x hx y hy).1.trans (le_add_of_nonneg_right (by positivity))
  | @attach X Y R R' S a b c left right inside overlap route side ihl ihr =>
    -- The incoming law is used only on the left. Its extension gives the
    -- actual three distances imposed on the entire right subtree.
    obtain ⟨L, hl⟩ := ihl T ht
    obtain ⟨M, hm⟩ := ihr L (fun x hx y hy => hl.root x (inside hx) y (inside hy))
    have matchCost : L.agrees M a b c := by
      have ha : a ∈ triple a b c := Or.inl rfl
      have hb : b ∈ triple a b c := Or.inr (Or.inl rfl)
      have hc : c ∈ triple a b c := Or.inr (Or.inr rfl)
      exact ⟨(hm.agree a ha b hb).symm, (hm.agree a ha c hc).symm,
        (hm.agree b hb c hc).symm⟩
    obtain ⟨N, keepL, keepR⟩ := L.glue M a b c X Y overlap matchCost
    have leftIn := left.nested.2
    have rightIn := right.nested.1.trans right.nested.2
    have inputIn := left.nested.1.trans leftIn
    -- Control a cross pair from above by an actual shortest route.
    have cross (x : V) (hx : x ∈ X) (y : V) (hy : y ∈ Y) : N.cost x y ≤ d x y := by
      obtain ⟨z, hz, eq⟩ := route x hx y hy
      have zl := leftIn (inside hz)
      have zr := rightIn hz
      rw [eq]
      apply (N.triangle x z y).trans
      rw [keepL x hx z zl, keepR z zr y hy]
      exact add_le_add (hl.upper x hx z zl) (hm.upper z zr y hy)
    have upper (x : V) (hx : x ∈ X ∪ Y) (y : V) (hy : y ∈ X ∪ Y) :
        N.cost x y ≤ d x y := by
      rcases hx with hx | hx <;> rcases hy with hy | hy
      · rw [keepL x hx y hy]
        exact hl.upper x hx y hy
      · exact cross x hx y hy
      · rw [N.symm x y, sym x y]
        exact cross y hy x hx
      · rw [keepR x hx y hy]
        exact hm.upper x hx y hy
    have root : Bounds d k R N := by
      intro x hx y hy
      rw [keepL x (leftIn hx) y (leftIn hy)]
      exact hl.root x hx y hy
    refine ⟨N, ?_, root, upper, ?_⟩
    · intro x hx y hy
      exact (keepL x (inputIn hx) y (inputIn hy)).trans (hl.agree x hx y hy)
    -- A pair lying entirely on one side uses the old bound verbatim.
    -- For a genuine cross pair take representatives in the left root.
    · have mixed (x : V) (hx : x ∈ X) (y : V) (hy : y ∈ Y) :
          k * d x y ≤ N.cost x y + 2 * (1 + k) * E.cost x y := by
        by_cases yLeft : y ∈ X
        · rw [keepL x hx y yLeft]
          exact hl.lower x hx y yLeft
        by_cases xRight : x ∈ Y
        · rw [keepR x xRight y hy]
          exact hm.lower x xRight y hy
        obtain ⟨u, hu, nearX⟩ := left.to_root diag x hx y yLeft
        obtain ⟨v, hv, nearY⟩ := side y hy x xRight
        rw [E.symm y x] at nearY
        have vr := inside hv
        have uX := upper u (Or.inl (leftIn hu)) x (Or.inl hx)
        rw [sym u x] at uX
        have vY := upper y (Or.inr hy) v (Or.inl (leftIn vr))
        apply bridge hk N x y u v _ nearX nearY uX vY (root u hu v vr).1
        rw [sym y v]
        linarith only [tri x u y, tri u v y]
      intro x hx y hy
      rcases hx with hx | hx <;> rcases hy with hy | hy
      · rw [keepL x hx y hy]
        exact hl.lower x hx y hy
      · exact mixed x hx y hy
      · rw [sym x y, N.symm x y, E.symm x y]
        exact mixed y hy x hx
      · rw [keepR x hx y hy]
        exact hm.lower x hx y hy

/-- At an empty root interface no law is prescribed. Adding the scaled
separator law once produces an actual finite cut embedding. Its upper
factor depends only on k and U, with k the *lower* local factor. -/
theorem embedding (tree : Tree d k E Set.univ R ∅) (hk : 0 < k)
    (diag : ∀ x, d x x = 0) (sym : ∀ x y, d x y = d y x)
    (tri : ∀ x y z, d x z ≤ d x y + d y z)
    (U : ℝ) (upper : ∀ x y, E.cost x y ≤ U * d x y) :
    ∃ L : Law V, ∀ x y, d x y ≤ L.cost x y ∧
      L.cost x y ≤ (1 + 2 * (1 + k) * U) / k * d x y := by
  obtain ⟨L, result⟩ := assemble tree hk.le diag sym tri (Law.blank 0 le_rfl)
    (by intro x hx; exact False.elim hx)
  have h : 0 ≤ 2 * (1 + k) := by positivity
  refine ⟨(L.plus (E.scale _ h)).scale k⁻¹ (by positivity), fun x y => ?_⟩
  simp only [Law.scale_cost, Law.plus_cost]
  constructor
  · exact (le_inv_mul_iff₀ hk).mpr (result.lower x trivial y trivial)
  · rw [div_eq_inv_mul, mul_assoc k⁻¹]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hk.le)
    linarith only [result.upper x trivial y trivial, mul_le_mul_of_nonneg_left (upper x y) h]

end GNRS.Assembly

#print axioms GNRS.Assembly.Law.trace_eq
#print axioms GNRS.Assembly.Law.glue
#print axioms GNRS.Assembly.Tree.nested
#print axioms GNRS.Assembly.Tree.to_root
#print axioms GNRS.Assembly.assemble
#print axioms GNRS.Assembly.embedding
