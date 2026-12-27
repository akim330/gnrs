import Proofs.Combinatorics.GNRSAssemblyCoreOrder
import Proofs.Combinatorics.GNRSAssemblyRefresh

/-!
# Prescribed finite sweeps and pattern masses

The relevant facts about a scalar sweep in §7 are its total mass,
its one-masses and the nesting of its rows. These characterize the
pattern weights without needing a common threshold grid across laws.
Use `Refresh.Grid.exists_grid` to realize each sweep on a finite type.
-/

noncomputable section
namespace GNRS.Assembly.Law

open Finset
open scoped Classical

variable {V : Type*} {X : Set V} {L : Law V} {u : V → ℝ} {r : ℝ} {a : V → Bool}

/-- Exact sweep data in the cutoff interval `[-r,r]`. -/
structure Sweep (L : Law V) (r : ℝ) (u : V → ℝ) : Prop where
  mass : L.mass = r + r
  oneMass : ∀ x, L.oneMass x = r + u x
  chain : ∀ i, 0 < L.w i → Nested Set.univ u (L.bit i)

/-- Realize a sweep at a specified cutoff, including both constant rows
with the appropriate weights. Equal levels lead to identical bits. -/
theorem exists_sweep [Fintype V] (u : V → ℝ) (hr : 0 ≤ r)
    (hu : ∀ x, u x ∈ Set.Icc (-r) r) : ∃ L : Law V, L.Sweep r u := by
  obtain ⟨g,hg,ok⟩ := Refresh.Grid.exists_grid (univ.image u) hr (by
    intro v hv
    obtain ⟨x,_,rfl⟩ := mem_image.mp hv
    exact hu x)
  subst r
  let P : Law V :=
    { Ω := g.atoms
      finite := inferInstance
      bit := fun t x => decide (t.val < u x)
      w := fun t => g.w t.val
      pos := fun t => (g.pos t t.property).le }
  refine ⟨P, ?_, ?_, ?_⟩
  · exact (sum_coe_sort g.atoms g.w).trans g.total
  · intro x
    change (∑ t : g.atoms, if decide (t.val < u x) then g.w t else 0) = _
    have h := ok (u x) (mem_image_of_mem _ (mem_univ x))
    unfold Refresh.Grid.Realizes at h
    simp only [Refresh.bit, mul_ite, mul_one, mul_zero] at h
    simpa only [decide_eq_true_eq] using
      (sum_coe_sort g.atoms fun t => if t < u x then g.w t else 0).trans h
  · intro t _ x _ y _ hxy htx
    exact decide_eq_true ((of_decide_eq_true htx).trans_le hxy)

/-- Nested sweeps have exact cost on every pair of vertices. -/
lemma Sweep.cost (hs : L.Sweep r u) (x y : V) : L.cost x y = |u x - u y| := by
  have le (v z : V) (h : u z ≤ u v) : L.cost v z = L.oneMass v - L.oneMass z := by
    unfold Law.cost Law.oneMass
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rcases (L.pos i).eq_or_lt with hi | hi
    · simp [← hi]
    have inc := hs.chain i hi z (Set.mem_univ _) v (Set.mem_univ _) h
    cases hv : L.bit i v <;> cases hz : L.bit i z <;> simp [hv,hz] at inc ⊢
  rcases le_total (u y) (u x) with h | h
  · rw [le x y h, hs.oneMass, hs.oneMass, add_sub_add_left_eq_sub,
      abs_of_nonneg (sub_nonneg.mpr h)]
  · rw [L.symm, abs_sub_comm, le y x h, hs.oneMass, hs.oneMass,
      add_sub_add_left_eq_sub, abs_of_nonneg (sub_nonneg.mpr h)]

/-- If a pattern of mass `w` sends `x` to one and `y` to zero, its mass is
bounded by the entire directed separation mass for that pair. -/
lemma twice_patternMass_le (L : Law V) {x y : V}
    (hx : x ∈ X) (hy : y ∈ X) (hax : a x = true) (hay : a y = false) :
    2 * L.patternMass X a ≤ L.cost x y + L.oneMass x - L.oneMass y := by
  unfold patternMass cost oneMass
  rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  by_cases same : Set.EqOn (L.bit i) a X
  · rw [ite_eq_left same, same hx, same hy, hax, hay]
    simp [two_mul]
  · rw [ite_eq_right same]
    cases L.bit i x <;> cases L.bit i y <;> simp
    linarith only [L.pos i]

/-- If all one-side levels exceed all zero-side levels by at least `w`,
the sweep contributes that much mass to the specified pattern.
The nonconstant hypothesis is needed at the two cutoff endpoints. -/
lemma Sweep.gap [Fintype V] (hs : L.Sweep r u) {w : ℝ}
    (one : ∃ x ∈ X, a x = true) (zero : ∃ y ∈ X, a y = false)
    (sep : ∀ x ∈ X, ∀ y ∈ X, a x = true → a y = false → w ≤ u x - u y) :
    w ≤ L.patternMass X a := by
  let s := X.toFinset.filter (fun v => a v = true)
  let t := X.toFinset.filter (fun v => a v = false)
  obtain ⟨x,hx,lo⟩ := s.exists_min_image u (by simpa [s,Finset.Nonempty] using one)
  obtain ⟨y,hy,hi⟩ := t.exists_max_image u (by simpa [t,Finset.Nonempty] using zero)
  obtain ⟨hx',ax⟩ := mem_filter.mp hx
  obtain ⟨hy',ay⟩ := mem_filter.mp hy
  have wle : w ≤ L.oneMass x - L.oneMass y := by
    rw [hs.oneMass, hs.oneMass, add_sub_add_left_eq_sub]
    exact sep x (Set.mem_toFinset.mp hx') y (Set.mem_toFinset.mp hy') ax ay
  apply wle.trans
  unfold Law.oneMass patternMass
  rw [← sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  rcases (L.pos i).eq_or_lt with hw | hw
  · simp [← hw]
  by_cases same : Set.EqOn (L.bit i) a X
  · rw [ite_eq_left same, same (Set.mem_toFinset.mp hx'), same (Set.mem_toFinset.mp hy'), ax, ay]
    simp
  -- A row separating the two closest levels in this direction must
  -- agree with the pattern throughout X by nesting.
  have inc : L.bit i x = true → L.bit i y = true := by
    intro bx
    by_contra by'
    apply same
    intro z hz
    have nz := Set.mem_toFinset.mpr hz
    cases az : a z
    · exact Bool.eq_false_iff.mpr fun bz => by' (hs.chain i hw z (Set.mem_univ _)
        y (Set.mem_univ _) (hi z (mem_filter.mpr ⟨nz,az⟩)) bz)
    · exact hs.chain i hw x (Set.mem_univ _) z (Set.mem_univ _)
        (lo z (mem_filter.mpr ⟨nz,az⟩)) bx
  rw [ite_eq_right same]
  cases bx : L.bit i x <;> cases by' : L.bit i y <;> simp [bx,by',hw.le] at inc ⊢

#print axioms exists_sweep
#print axioms Sweep.cost
#print axioms twice_patternMass_le
#print axioms Sweep.gap

end GNRS.Assembly.Law
