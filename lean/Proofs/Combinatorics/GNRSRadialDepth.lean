import Proofs.Combinatorics.GNRSRadialLaw
import Proofs.Combinatorics.HeightErosion

/-!
# From a directed variation bound to eroded scalar rows

In §3.3 of `Papers/gnrs-article.tex` erosion takes place on the original
metric, restricted to a set of test vertices. We keep the ambient vertex
type and take the minimum only over inactive vertices of this set.
An all-one row there is simply replaced by zero. The directed variation
hypothesis controls the union of drops without counting their witnesses.
-/

noncomputable section
open scoped Classical
namespace GNRS.Trace.Radial
open Assembly HeightErosion Finset

variable {V : Type*} {T : Set V} {d : V → V → ℝ} {H h : V → ℝ}
  {L : Law V} {K : ℝ} {x y : V}

/-- Metric and contraction assumptions, required only on the test set. -/
structure Geometry (T : Set V) (d : V → V → ℝ) (H h : V → ℝ) : Prop where
  self : ∀ x ∈ T, d x x = 0
  symm : ∀ x ∈ T, ∀ y ∈ T, d x y = d y x
  tri : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, d x z ≤ d x y + d y z
  high : ∀ x ∈ T, ∀ y ∈ T, |H x - H y| ≤ d x y
  low : ∀ x ∈ T, ∀ y ∈ T, |h x - h y| ≤ d x y
  major : ∀ x ∈ T, h x ≤ H x

/-- Restriction from a different metric works when its directed costs
are no greater than the ones used to define erosion. -/
theorem restrict_variation {d' : V → V → ℝ} {H' : V → ℝ}
    (var : DirectedVariation L d' H' Set.univ K)
    (le : ∀ x ∈ T, ∀ y ∈ T, d' x y + H' x - H' y ≤ d x y + H x - H y) :
    DirectedVariation L d H T K := by
  intro x hx r hr
  refine le_trans (sum_le_sum ?_) (var x (Set.mem_univ x) r hr)
  intro i _
  split
  · next hi =>
      obtain ⟨on, y, hy, off, close⟩ := hi
      rw [ite_eq_left ⟨on, y, Set.mem_univ _, off, (le _ hx _ hy).trans close⟩]
  · split <;> first | exact le_rfl | exact L.pos i

/-- A row's zero set in the test region. -/
def inactive (T : Set V) (b : V → Bool) : Set V := {z | z ∈ T ∧ b z = false}

/-- Directed distance to a zero of a row. Constant rows can be discarded. -/
def depth (T : Set V) (d : V → V → ℝ) (H : V → ℝ) (b : V → Bool) (x : V) : ℝ :=
  if (inactive T b).Nonempty then
    sInf ((fun z => d x z + H x - H z) '' inactive T b)
  else 0

/-- Weighted indicator in the definition of directed variation. -/
def bad (L : Law V) (T : Set V) (d : V → V → ℝ) (H : V → ℝ) (x : V)
    (r : ℝ) (i : L.Ω) : ℝ :=
  if L.bit i x = true ∧ ∃ y ∈ T, L.bit i y = false ∧ d x y + H x - H y ≤ r
  then L.w i else 0

/-- Erode one bit by the height gap at its evaluation point. -/
def eroded (T : Set V) (d : V → V → ℝ) (H h : V → ℝ) (b : V → Bool) (x : V) : ℝ :=
  fraction (H x - h x) (depth T d H b x)

variable [Fintype V] {b : V → Bool}

/-- The finite minimum supplies an actual witness. -/
lemma depth_spec (d : V → V → ℝ) (H : V → ℝ) (x : V) (hn : (inactive T b).Nonempty) :
    (∃ z ∈ inactive T b, depth T d H b x = d x z + H x - H z) ∧
    ∀ z ∈ inactive T b, depth T d H b x ≤ d x z + H x - H z := by
  let f (z : V) := d x z + H x - H z
  obtain ⟨v, hv, hm⟩ := Set.exists_min_image _ f (Set.toFinite _) hn
  have least : IsLeast (f '' inactive T b) (f v) := by
    refine ⟨Set.mem_image_of_mem _ hv, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact hm _ hz
  rw [depth, ite_eq_left hn, least.csInf_eq]
  exact ⟨⟨v, hv, rfl⟩, hm⟩

/-- A positive depth bounded by r witnesses a drop counted by variation. -/
lemma depth_bad {r : ℝ} (self : d x x = 0)
    (hp : 0 < depth T d H b x) (hr : depth T d H b x ≤ r) (hx : x ∈ T) :
    b x = true ∧ ∃ y ∈ T, b y = false ∧ d x y + H x - H y ≤ r := by
  have ne : (inactive T b).Nonempty := by
    by_contra h
    simp [depth, h] at hp
  obtain ⟨⟨y, ⟨hy, off⟩, eq⟩, le⟩ := depth_spec d H x ne
  refine ⟨?_, y, hy, off, eq.ge.trans hr⟩
  cases e : b x
  · have t := le x ⟨hx, e⟩
    rw [self] at t
    linarith only [hp, t]
  · rfl

/-- Apply the triangle inequality to a minimizing witness for y. -/
lemma depth_sub (hx : x ∈ T) (hy : y ∈ T)
    (tri : ∀ v ∈ T, ∀ w ∈ T, ∀ z ∈ T, d v z ≤ d v w + d w z)
    (high : |H x - H y| ≤ d x y) (b : V → Bool) :
    depth T d H b x - depth T d H b y ≤ d x y + H x - H y := by
  by_cases hn : (inactive T b).Nonempty
  · obtain ⟨z, hz, ez⟩ := (depth_spec d H y hn).1
    have h₁ := (depth_spec d H x hn).2 z hz
    linarith only [ez, h₁, tri x hx y hy z hz.1]
  · rw [depth, depth, ite_eq_right hn, ite_eq_right hn]
    linarith only [(abs_le.mp high).1]

/-- Apply the scalar loss calculation with the two actual row depths. -/
theorem erosion_drop (geo : Geometry T d H h) (var : DirectedVariation L d H T K)
    (hK : 0 ≤ K) (hx : x ∈ T) (hy : y ∈ T) :
    (∑ i, L.w i * max (eroded T d H h (L.bit i) x - eroded T d H h (L.bit i) y) 0) ≤
      16 * K * (d x y + h x - h y) := by
  have high := geo.high x hx y hy
  have low := geo.low x hx y hy
  apply total L.w (fun i => depth T d H (L.bit i) x) (fun i => depth T d H (L.bit i) y)
    (H x - h x) (H y - h y) _ _ L.pos
    (sub_nonneg.mpr (geo.major x hx)) (sub_nonneg.mpr (geo.major y hy))
    (by linarith only [(abs_le.mp low).1]) hK (by linarith only [(abs_le.mp high).1])
  · intro i
    linarith only [depth_sub hx hy geo.tri high (L.bit i)]
  · intro r hr
    refine le_trans (sum_le_sum ?_) (var x hx r hr)
    intro i _
    split
    · next hp =>
        rw [ite_eq_left (depth_bad (geo.self x hx) hp.1 hp.2 hx)]
    · split <;> first | exact le_rfl | exact L.pos i

/-- An inactive bit becomes zero, including at zero gap. -/
lemma eroded_off (hx : x ∈ T) (self : d x x = 0) (major : h x ≤ H x) (off : b x = false) :
    eroded T d H h b x = 0 := by
  have le := (depth_spec d H x (b := b) (T := T) ⟨x, hx, off⟩).2 x ⟨hx, off⟩
  rw [self] at le
  apply le_antisymm _ (bounds _ _).1
  by_contra! pos
  have hp := (survived (sub_nonneg.mpr major) pos).1
  linarith only [hp, le]

/-- A separated active bit either survives with full value or is
charged to the union of drops at radius three times its gap. -/
lemma eroded_on (L : Law V) (i : L.Ω) (hy : y ∈ T) (major : h x ≤ H x)
    (on : L.bit i x = true) (off : L.bit i y = false) :
    L.w i ≤ L.w i * eroded T d H h (L.bit i) x +
      bad L T d H x (3 * (H x - h x)) i := by
  let b := L.bit i
  let r := H x - h x
  let p := depth T d H b x
  have hr : 0 ≤ r := sub_nonneg.mpr major
  rcases (bounds r p).2.eq_or_lt with he | lt
  · change L.w i ≤ L.w i * fraction r p + _
    rw [he, mul_one]
    exact le_add_of_nonneg_right (by unfold bad; split <;> first | exact le_rfl | exact L.pos i)
  · have hp : p ≤ 3 * r := by
      have t := mul_le_mul_of_nonneg_right (bounds r p).2 hr
      linarith only [missing hr lt, t]
    obtain ⟨z, ⟨hz, ez⟩, eq⟩ := (depth_spec d H x (b := b) (T := T) ⟨y, hy, off⟩).1
    unfold bad
    rw [ite_eq_left ⟨on, z, hz, ez, eq.ge.trans hp⟩]
    exact le_add_of_nonneg_left (mul_nonneg (L.pos i) (bounds _ _).1)

/-- Recover the old disagreement except for the two sets of charged rows. -/
theorem erosion_cost (geo : Geometry T d H h) (var : DirectedVariation L d H T K)
    (hx : x ∈ T) (hy : y ∈ T) :
    L.cost x y - 3 * K * ((H x - h x) + (H y - h y)) ≤
      ∑ i, L.w i * |eroded T d H h (L.bit i) x - eroded T d H h (L.bit i) y| := by
  have weight (v : V) (i : L.Ω) : 0 ≤ bad L T d H v (3 * (H v - h v)) i := by
    unfold bad
    split <;> first | exact le_rfl | exact L.pos i
  have point : L.cost x y ≤
      (∑ i, L.w i * |eroded T d H h (L.bit i) x - eroded T d H h (L.bit i) y|) +
        (∑ i, bad L T d H x (3 * (H x - h x)) i) + ∑ i, bad L T d H y (3 * (H y - h y)) i := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    split
    · exact add_nonneg (add_nonneg (mul_nonneg (L.pos i) (abs_nonneg _)) (weight x i)) (weight y i)
    · next diff =>
        cases ex : L.bit i x <;> cases ey : L.bit i y
        · exact False.elim (diff (ex.trans ey.symm))
        · rw [eroded_off hx (geo.self _ hx) (geo.major _ hx) ex, zero_sub, abs_neg]
          exact (eroded_on L i hx (geo.major _ hy) ey ex).trans
            (add_le_add_left ((mul_le_mul_of_nonneg_left (le_abs_self _) (L.pos i)).trans
              (le_add_of_nonneg_right (weight x i))) _)
        · rw [eroded_off hy (geo.self _ hy) (geo.major _ hy) ey, sub_zero]
          exact (eroded_on L i hy (geo.major _ hx) ex ey).trans
            ((add_le_add_left (mul_le_mul_of_nonneg_left (le_abs_self _) (L.pos i)) _).trans
              (le_add_of_nonneg_right (weight y i)))
        · exact False.elim (diff (ex.trans ey.symm))
  have atX : (∑ i, bad L T d H x (3 * (H x - h x)) i) ≤ K * (3 * (H x - h x)) :=
    var x hx _ (mul_nonneg (by norm_num) (sub_nonneg.mpr (geo.major _ hx)))
  have atY : (∑ i, bad L T d H y (3 * (H y - h y)) i) ≤ K * (3 * (H y - h y)) :=
    var y hy _ (mul_nonneg (by norm_num) (sub_nonneg.mpr (geo.major _ hy)))
  linarith only [point, atX, atY]

#print axioms restrict_variation
#print axioms depth_spec
#print axioms depth_bad
#print axioms depth_sub
#print axioms erosion_drop
#print axioms eroded_off
#print axioms eroded_on
#print axioms erosion_cost

end GNRS.Trace.Radial
