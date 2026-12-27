import Proofs.Combinatorics.GNRSWidthAvoidLaunch

/-!
# Separator comparisons at near anchors

For the second test of `sub:widthsep` in `Papers/gnrs-article.tex`,
the difference of launch distances from the tested point and a near
anchor is at least half the current station distance. The active
markers lose at most another fifth. Condition only on bump coefficients
for this estimate, then intersect its event with the far event.
-/

noncomputable section
open scoped Classical
namespace GNRS.Width.Avoid
open Assembly Finset

variable {X : Type*}

/-- A near set of true anchors and a far condition on all remaining
recorded points. For the first test use the empty near set. -/
def Split (D : X → X → ℝ) (r : X → ℝ) (A C : Set X) (π : X → X)
    (τ t : ℝ) (x : X) : Prop :=
  ∃ T ⊆ A, (∀ z ∈ T, D x z ≤ 5*t/4 ∧ t/2 ≤ r x - r z) ∧
    (∀ y ∈ C, π y ∉ T → τ*r x < D x y)

namespace Launch
variable [PseudoMetricSpace X] [Fintype X]
  {J : Finset ℤ} {r R H h0 : X → ℝ} {x : X} {A B C T : Set X}
  {π : X → X} {label : ℤ → X → X} {n k m : ℕ} {M b a c ε t τ p : ℝ}
  (L : Launch B r)

include L

omit [Fintype X] in
/-- A relevant marker loses at most `t/5` of its anchor's advantage. -/
theorem advantage (S : Station dist H R A C π k m M b)
    (hM : 0 < M) {y : X} (hy : y ∈ C) (near : t/2 ≤ r x - r (π y))
    (scale : R y ≤ t/(10*M)) : 3*t/10 ≤ r x - r y := by
  have h := (le_div_iff₀ (by positivity : 0 < 10*M)).mp scale
  have gap := (le_abs_self _).trans ((L.lip y (π y)).trans (S.close _ hy))
  linarith only [h,near,gap]

/-- Use the launch coefficient for all near comparisons, with different
forbidden intervals but the same grid. -/
theorem near (cfg : Parameters k m c 1 ε) (S : Station dist H R A C π k m M b)
    (hn : cfg.n₀ ≤ n) (hM : 0 < M) (ha : 0 < a) (hc : c ≤ 3*a/10)
    (hτ : 0 ≤ τ) (base : Prepared dist H h0 a) (ht : 0 < t) (sub : T ⊆ A)
    (lip : ∀ z ∈ A, |H x - H z| ≤ dist x z)
    (geom : ∀ z ∈ T, dist x z ≤ 5*t/4 ∧ t/2 ≤ r x - r z) :
    1-ε ≤ (samples n J r label τ).chance
      (Pass h0 a {y | y ∈ C ∧ π y ∈ T} x (cfg.δ*t)) := by
  rw [samples,Trial.chance_map]
  apply cube_lower none
  intro w unit
  let g (u : ℝ) := scalar r label τ (Function.update w none u)
  let f (u : ℝ) := shifted h0 a (g u)
  have good (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1) : Free dist B (g u) := by
    apply scalar_free L.ne L.zero L.nn L.lip label hτ
    intro i
    by_cases eq : i = none
    · rw [eq,Function.update_self]
      exact hu
    · rw [Function.update_of_ne eq]
      exact unit _
  have step (v : X) (u s : ℝ) : f u v - f s v = a*r v*(u-s) := by
    unfold f shifted g
    rw [add_sub_add_left_eq_sub, ← mul_sub, scalar_step, Schedule.slope]
    ring
  apply cfg.near S hn ht hM zero_le_one le_rfl
    (fun u hu v _ z _ => base.field ha (good u hu) v z) sub (v := fun u => f u x)
  · intro u hu z hz
    have h := base.true_lip ha (good u hu) (lip _ (sub hz))
    exact h.trans (by linarith only [(geom z hz).1,ht])
  intro y hy ht' scale
  have adv := L.advantage S hM hy (geom _ ht').2 scale
  have slope : c*t ≤ a*(r x-r y) := by
    linarith only [mul_le_mul_of_nonneg_left adv ha.le,mul_le_mul_of_nonneg_right hc ht.le]
  apply affine (slope.trans (le_abs_self _))
  intro u _ s _
  change f u x - f u y - (f s x - f s y) = _
  rw [sub_sub_sub_comm, step, step]
  ring

/-- Both conditional bounds hold on the same coefficient block.
The partition was fixed independently, so a union bound now applies. -/
theorem gap (cfg : Parameters k m (a*p*τ/12) 1 (1/4))
    (S : Station dist H R A C π k m M b)
    (hn : cfg.n₀ ≤ n) (hM : 0 < M) (ha : 0 < a) (small : a ≤ 1)
    (hτ : 0 < τ) (narrow : τ ≤ 1) (hp : 0 < p) (hp' : p ≤ 1/8)
    (base : Prepared dist H h0 a) (ht : 0 < t) (mon : t ≤ r x)
    (lip : ∀ z ∈ A, |H x - H z| ≤ dist x z)
    (geom : Split dist r A C π τ t x)
    (z : J) (lo : 2^z.val ≤ r x) (hi : r x < 2*2^z.val)
    (parts : Parts dist (τ*2^z.val) (label z.val))
    (pad : Padded dist p (τ*2^z.val) x (label z.val)) :
    1/2 ≤ (samples n J r label τ).chance (Pass h0 a C x (cfg.δ*t)) := by
  obtain ⟨T, sub, near, far⟩ := geom
  have hc : a*p*τ/12 ≤ 3*a/10 := by
    have pτ := (mul_le_of_le_one_right hp.le narrow).trans hp'
    linarith only [mul_le_mul_of_nonneg_left pτ ha.le,ha]
  have first := L.near (J := J) (label := label) cfg S hn hM ha hc hτ.le base ht sub lip near
  have second := L.far cfg S hn hM ha small hτ narrow hp hp' base (ht.trans_le mon)
    (T := {y | y ∈ C ∧ π y ∉ T}) (fun _ hy => hy.1) (fun _ hy => far _ hy.1 hy.2)
    z lo hi parts pad (mul_le_mul_of_nonneg_left mon cfg.positive.le)
  refine le_trans (by norm_num) (Trial.chance_both _ first second ?_)
  intro i hit miss y hy
  by_cases h : π y ∈ T
  · exact hit y ⟨hy,h⟩
  · exact miss y ⟨hy,h⟩

#print axioms advantage
#print axioms near
#print axioms gap

end Launch
end GNRS.Width.Avoid
