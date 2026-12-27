import Proofs.Combinatorics.CliqueAssembly
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FieldSimp

/-!
# Real coordinates and radial interpolation of cut laws

The interpolation used for short sides of a triangle is a map of
vectors, not a convex combination of distances with varying weights.
Here we implement it by finite scalar coordinates and convert back
to honest cuts.
-/

noncomputable section
namespace GNRS.Assembly.Law

variable {V : Type*}

lemma nonneg (L : Law V) (x y : V) : 0 ≤ L.cost x y := by
  unfold cost
  refine Finset.sum_nonneg fun i _ => ?_
  split
  · exact le_rfl
  · exact L.pos i

/-- A single cut of a given nonnegative weight. -/
def one (tag : V → Bool) (w : ℝ) (hw : 0 ≤ w) : Law V where
  Ω := Unit
  finite := inferInstance
  w _ := w
  pos _ := hw
  bit _ := tag

@[simp] lemma one_cost (tag : V → Bool) (w : ℝ) (hw : 0 ≤ w) (x y : V) :
    (one tag w hw).cost x y = if tag x = tag y then 0 else w := by
  change (∑ _i : Unit, if tag x = tag y then (0:ℝ) else w) = _
  simp

/-- On an arbitrary finite subset, realize the distance on the real
line by successively adding one bottom level of the threshold sweep. -/
private theorem scalarOn (f : V → ℝ) (s : Finset V) :
    ∃ L : Law V, ∀ x ∈ s, ∀ y ∈ s, L.cost x y = |f x - f y| := by
  classical
  induction s using Finset.strongInductionOn generalizing f with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with empty | full
    · exact ⟨blank 0 le_rfl, by simp [empty]⟩
    obtain ⟨a, ha, least⟩ := s.exists_min_image f full
    let rest := s.erase a
    rcases rest.eq_empty_or_nonempty with empty | full'
    · have same (z : V) (hz : z ∈ s) : z = a := by
        by_contra ne
        have hz' : z ∈ rest := Finset.mem_erase.mpr ⟨ne, hz⟩
        rw [empty] at hz'
        exact Finset.notMem_empty _ hz'
      refine ⟨blank 0 le_rfl, fun x hx y hy => ?_⟩
      simp [same x hx, same y hy]
    obtain ⟨b, hb, next⟩ := rest.exists_min_image f full'
    obtain ⟨L, cost⟩ := ih rest (Finset.erase_ssubset ha) f
    -- Copy the second-lowest row to the new minimum vertex. The extra
    -- singleton cut pays the difference, possibly zero for tied values.
    let copy (z : V) := if z = a then b else z
    let tag (z : V) := decide (z = a)
    let M : Law V := { L with bit := fun i z => L.bit i (copy z) }
    have same (x y : V) : M.cost x y = L.cost (copy x) (copy y) := rfl
    have gap : 0 ≤ f b - f a := sub_nonneg.mpr (least b (Finset.mem_of_mem_erase hb))
    let N := M.plus (one tag (f b - f a) gap)
    have bottom (y : V) (hy : y ∈ rest) : N.cost a y = |f a - f y| := by
      have ne := (Finset.mem_erase.mp hy).1
      have by' := next y hy
      have ay := least y (Finset.mem_of_mem_erase hy)
      have h : N.cost a y = L.cost b y + (f b - f a) := by
        simp [N, same, copy, tag, ne]
      rw [h, cost b hb y hy, abs_of_nonpos (sub_nonpos.mpr by'),
        abs_of_nonpos (sub_nonpos.mpr ay)]
      ring
    refine ⟨N, fun x hx y hy => ?_⟩
    by_cases xa : x = a
    · subst x
      by_cases ya : y = a
      · simp [ya]
      · exact bottom y (Finset.mem_erase.mpr ⟨ya,hy⟩)
    by_cases ya : y = a
    · subst y
      rw [N.symm, abs_sub_comm]
      exact bottom x (Finset.mem_erase.mpr ⟨xa,hx⟩)
    have xr : x ∈ rest := Finset.mem_erase.mpr ⟨xa,hx⟩
    have yr : y ∈ rest := Finset.mem_erase.mpr ⟨ya,hy⟩
    simpa [N, same, copy, tag, xa, ya] using cost x xr y yr

/-- Any single real coordinate on a finite domain gives a cut law. -/
theorem scalar [Finite V] (f : V → ℝ) :
    ∃ L : Law V, ∀ x y, L.cost x y = |f x - f y| := by
  let _ := Fintype.ofFinite V
  obtain ⟨L, ok⟩ := scalarOn f Finset.univ
  exact ⟨L, fun x y => ok x (Finset.mem_univ _) y (Finset.mem_univ _)⟩

/-- Sum scalar cut representations over a finite set of coordinates. -/
theorem coordinates [Finite V] {ι : Type*} (s : Finset ι) (f : ι → V → ℝ) :
    ∃ L : Law V, ∀ x y, L.cost x y = ∑ i ∈ s, |f i x - f i y| := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨blank 0 le_rfl, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨L, hL⟩ := ih
    obtain ⟨M, hM⟩ := scalar (f i)
    exact ⟨M.plus L, fun x y => by simp [hL, hM, Finset.sum_insert hi]⟩

/-- Bounds and identities for the interpolation from the constant
image of a to the original map L. The parameters of different points
need not agree, but stay between zero and one. -/
structure Radial (L : Law V) (a : V) (w : V → ℝ) (M : Law V) : Prop where
  /-- Relative to the center, the norm is multiplied by the parameter. -/
  center : ∀ x, M.cost x a = w x * L.cost x a
  /-- Where both parameters are one nothing changes. -/
  unchanged : ∀ x y, w x = 1 → w y = 1 → M.cost x y = L.cost x y
  /-- If y is sent to the center, only the radius of x matters. -/
  collapsed : ∀ x y, w y = 0 → M.cost x y = w x * L.cost x a
  /-- Interpolate at a common parameter and then correct the radius
  of the second point, which can be chosen as the nearer one. -/
  upper : ∀ x y, M.cost x y ≤ w x * L.cost x y + |w x - w y| * L.cost y a

/-- Radial interpolation is realized by orienting each bit away from
a, turning it into a coordinate of height zero or its cut weight, and
multiplying the coordinate by w before taking its threshold cuts. -/
theorem radial [Finite V] (L : Law V) (a : V) (w : V → ℝ) (hw : ∀ x, 0 ≤ w x) :
    ∃ M : Law V, Radial L a w M := by
  let f (i : L.Ω) (x : V) := if L.bit i x = L.bit i a then 0 else L.w i
  have dist (x y : V) : (∑ i, |f i x - f i y|) = L.cost x y := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases Bool.eq_false_or_eq_true (L.bit i x) with hx | hx <;>
      rcases Bool.eq_false_or_eq_true (L.bit i y) with hy | hy <;>
      rcases Bool.eq_false_or_eq_true (L.bit i a) with ha | ha <;>
      simp [f, hx, hy, ha, abs_of_nonneg (L.pos i)]
  have radii (y : V) : (∑ i, |f i y|) = L.cost y a := by
    simpa [f] using dist y a
  obtain ⟨M, cost⟩ := coordinates Finset.univ (fun i x => w x * f i x)
  refine ⟨M, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [cost, ← radii, Finset.mul_sum]
    have atCenter (i : L.Ω) : f i a = 0 := by simp [f]
    simp [atCenter, abs_mul, abs_of_nonneg (hw x)]
  · intro x y hx hy
    simpa [cost, hx, hy] using dist x y
  · intro x y hy
    rw [cost, ← radii, Finset.mul_sum]
    simp [hy, abs_mul, abs_of_nonneg (hw x)]
  · intro x y
    rw [cost, ← dist x y, ← radii y, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    calc
      _ = |w x * (f i x - f i y) + (w x - w y) * f i y| := by
        congr 1
        ring
      _ ≤ _ := by
        apply (abs_add_le _ _).trans
        rw [abs_mul, abs_mul, abs_of_nonneg (hw x)]

end GNRS.Assembly.Law

#print axioms GNRS.Assembly.Law.nonneg
#print axioms GNRS.Assembly.Law.one_cost
#print axioms GNRS.Assembly.Law.scalar
#print axioms GNRS.Assembly.Law.coordinates
#print axioms GNRS.Assembly.Law.radial
