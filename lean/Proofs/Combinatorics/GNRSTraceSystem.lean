import Proofs.Combinatorics.GNRSTrace

/-!
# The abstract walk laws for finite concatenations

Bounds on a single allowed segment propagate under concatenation
because any point in the second ball lies in the ball of the joined
walk. Replacing a subwalk preserves the prefix and suffix data and
therefore changes the signed functional by the difference on the
replaced portion even when some costs are negative.
-/

noncomputable section
namespace GNRS.Trace
open Changing

variable {X : Type*} [MetricSpace X] {E : Data X → Prop} {H : X → ℝ}
  {p q : Data X}

theorem Bounds.join (hp : Bounds H p) (hq : Bounds H q) (e : p.dst = q.src) :
    Bounds H (p.join q) := by
  have front (y : X) (hy : dist p.src y ≤ p.len) : dist (p.join q).src y ≤ (p.join q).len :=
    hy.trans (le_add_of_nonneg_right (dist_nonneg.trans hq.endpoint))
  have back (y : X) (hy : dist q.src y ≤ q.len) : dist (p.join q).src y ≤ (p.join q).len := by
    rw [← e] at hy
    exact (dist_triangle p.src p.dst y).trans (add_le_add hp.endpoint hy)
  constructor
  · exact back _ hq.endpoint
  · exact (congrArg₂ (· + ·) hp.one hq.one)
  · change p.plus 1 + q.plus 1 - (p.minus 1 + q.minus 1) =
      p.len + q.len - (H q.dst - H p.src)
    have h₁ := hp.signed
    have h₂ := hq.signed
    rw [Data.cost, LinearMap.sub_apply, e] at h₁
    rw [Data.cost, LinearMap.sub_apply] at h₂
    linarith only [h₁, h₂]
  · intro f g hfg
    exact add_le_add (hp.mono f g fun y hy => hfg y (front y hy))
      (hq.mono f g fun y hy => hfg y (back y hy))
  · intro f g hfg
    change p.plus f + q.plus f ≤ 3 * (p.ds g + q.ds g)
    rw [mul_add]
    exact add_le_add (hp.plus f g fun y hy => hfg y (front y hy))
      (hq.plus f g fun y hy => hfg y (back y hy))
  · intro f g hfg
    change p.minus f + q.minus f ≤ 1 / 1000 * (p.ds g + q.ds g)
    rw [mul_add]
    exact add_le_add (hp.minus f g fun y hy => hfg y (front y hy))
      (hq.minus f g fun y hy => hfg y (back y hy))

theorem Valid.bounds (hp : Valid E p) (h : ∀ p, E p → Bounds H p) : Bounds H p := by
  induction hp with
  | stop x => constructor <;> simp [Data.stop, Data.cost]
  | step e => exact h _ e
  | join _ _ e u v => exact u.join v e

/-- Availability of shortest paths in the original metric. -/
def Geodesic (E : Data X → Prop) : Prop :=
  ∀ x y : X, ∃ p : Data X, Valid E p ∧ p.src = x ∧ p.dst = y ∧ p.len = dist x y

/-- All finite concatenations with partial edges allowed. -/
def walks (E : Data X → Prop) (H : X → ℝ)
    (h : ∀ p, E p → Bounds H p) (hg : Geodesic E) : Walks X {p // Valid E p} where
  src p := p.val.src
  dst p := p.val.dst
  len p := p.val.len
  endpoint p := (p.property.bounds h).endpoint
  shortest x y := by
    obtain ⟨p, hp, hs, ht, hl⟩ := hg x y
    exact ⟨⟨p, hp⟩, hs, ht, hl⟩
  ds p := p.val.ds
  plus p := p.val.plus
  minus p := p.val.minus
  ω p := p.val.cost
  decompose _ _ := rfl
  ds_one p := (p.property.bounds h).one
  H := H
  ω_one p := (p.property.bounds h).signed
  ds_mono p := (p.property.bounds h).mono
  plus_le p := (p.property.bounds h).plus
  minus_le p := (p.property.bounds h).minus
  subwalk q p := Sub E q.val p.val
  replace := by
    rintro ⟨q, _⟩ ⟨p, _⟩ ⟨u, hu⟩ ⟨l, r, hl, hr, h₁, h₂, hp⟩ hx hy
    change u.src = q.src at hx
    change u.dst = q.dst at hy
    have hv := (hl.join hu (h₁.trans hx.symm)).join hr (hy.trans h₂)
    change p = (l.join q).join r at hp
    subst p
    refine ⟨⟨_, hv⟩, rfl, rfl, ?_⟩
    intro f
    change ((l.join u).join r).cost f + q.cost f =
      ((l.join q).join r).cost f + u.cost f
    simp only [Data.cost, Data.join, LinearMap.sub_apply, LinearMap.add_apply]
    ring

/-- Project to the arclength interval to obtain constant ends. -/
theorem parametrize (h : ∀ p, E p → Bounds H p) (hg : Geodesic E)
    (hr : ∀ p, Valid E p → ∃ Q, Runs E p Q) (p : {p // Valid E p}) :
    ∃ Q, (walks E H h hg).Parametrized p Q := by
  obtain ⟨Q, hQ⟩ := hr _ p.property
  let R := fun t => Q (Set.projIcc 0 p.val.len hQ.nonneg t)
  have agree (t : ℝ) (ht : t ∈ Set.Icc 0 p.val.len) : R t = Q t := by
    simp only [R, Set.projIcc_of_mem hQ.nonneg ht]
  refine ⟨R, ?_, ?_, ?_, ?_⟩
  · intro t ht
    change R t = p.val.src
    simpa only [R, Set.projIcc_of_le_left hQ.nonneg ht] using hQ.left
  · intro t ht
    change R t = p.val.dst
    simpa only [R, Set.projIcc_of_right_le hQ.nonneg ht] using hQ.right
  · intro x y hx hxy hy
    obtain ⟨q, hq, hs, hl, e, e'⟩ := hQ.sub x y hx hxy hy
    exact ⟨⟨q,hq⟩, hs, hl, e.trans (agree _ ⟨hx, hxy.trans hy⟩).symm,
      e'.trans (agree _ ⟨hx.trans hxy, hy⟩).symm⟩
  · intro f
    exact (hQ.ds f).trans (MeasureTheory.setIntegral_congr_fun measurableSet_Icc
      fun t ht => congrArg f (agree t ht).symm)

#print axioms Bounds.join
#print axioms Valid.bounds
#print axioms walks
#print axioms parametrize

end GNRS.Trace
