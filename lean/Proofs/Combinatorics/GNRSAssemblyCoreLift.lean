import Proofs.Combinatorics.GNRSAssemblyCoreGlue
import Mathlib.Analysis.Convex.Cone.Extension

/-!
# Exact extension in submodular order

This proves `lem:lift` of `Papers/gnrs-article.tex` with Mathlib's algebraic
`riesz_extension`. Write `L` for the incoming law on the adhesion `X` and
`M` for the proposed upper law. On pairs of a test `F` reading only `X`
and a real number `t`, prescribe the functional `L(F) + t`. Extend it
positively on the cone of pairs for which some submodular `H` satisfies
`F + H ≥ 0` and `t = M(H)`. Minimizing `H` on each fiber proves the
necessary positivity on the initial domain.

The extended functional at `(F,0)` is positive on nonnegative tests and
bounded above by `M(F)` for every submodular test. Its values on point
indicators give the desired finite law, with the exact incoming trace.
This avoids a separate compactness and separation argument.
-/

noncomputable section
namespace GNRS.Assembly.Law

open Finset
open scoped Classical

variable {V : Type*} {L M N : Law V} {X Y : Set V} {F H : (V → Bool) → ℝ}

/-- Submodularity on rows, with union and intersection taken bitwise. -/
def Submodular (F : (V → Bool) → ℝ) : Prop :=
  ∀ a b, F (a ⊔ b) + F (a ⊓ b) ≤ F a + F b

/-- Domination on the trace on `X`. A test may have arbitrary real values
and need only depend on the bits on `X`. -/
def Below (L M : Law V) (X : Set V) : Prop :=
  ∀ F, Reads X F → Submodular F → L.integral F ≤ M.integral F

lemma Below.mono (h : L.Below M Y) (sub : X ⊆ Y) : L.Below M X :=
  fun F hf => h F fun a b hab => hf a b (hab.mono sub)

lemma Below.trans (h : L.Below M X) (h' : M.Below N X) : L.Below N X :=
  fun F hf hs => (h F hf hs).trans (h' F hf hs)

lemma AgreeOn.below (h : L.AgreeOn M X) : L.Below M X :=
  fun F hf _ => (h F hf).le

lemma integral_add (L : Law V) (F H : (V → Bool) → ℝ) :
    L.integral (F + H) = L.integral F + L.integral H := by
  simp [integral, mul_add, sum_add_distrib]

lemma integral_smul (L : Law V) (c : ℝ) (F : (V → Bool) → ℝ) :
    L.integral (c • F) = c * L.integral F := by
  simp only [integral, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma integral_mono (L : Law V) (h : ∀ a, F a ≤ H a) : L.integral F ≤ L.integral H :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h _) (L.pos i)

/-- Computing the least test value over all extensions of each pattern
preserves submodularity. The minimizing extension can depend on the pattern. -/
private theorem minimize [Fintype V] (X : Set V) (hs : Submodular H) :
    ∃ f, Reads X f ∧ Submodular f ∧ (∀ a, f a ≤ H a) ∧
      ∀ a, ∃ b, Set.EqOn b a X ∧ f a = H b := by
  have opt (a : V → Bool) : ∃ b, Set.EqOn b a X ∧
      ∀ c, Set.EqOn c a X → H b ≤ H c := by
    let s := univ.filter fun b => Set.EqOn b a X
    have mem (b : V → Bool) : b ∈ s ↔ Set.EqOn b a X := by simp [s]
    obtain ⟨b, hb, best⟩ := s.exists_min_image H ⟨a, (mem a).mpr fun _ _ => rfl⟩
    exact ⟨b, (mem b).mp hb, fun c hc => best c ((mem c).mpr hc)⟩
  choose pick same best using opt
  refine ⟨fun a => H (pick a), ?_, ?_, fun a => best a a (fun _ _ => rfl),
    fun a => ⟨pick a, same a, rfl⟩⟩
  · intro a b hab
    exact le_antisymm (best a _ ((same b).trans hab.symm)) (best b _ ((same a).trans hab))
  · -- The union and intersection of two minimizers are feasible for the
    -- corresponding two fibers, even if those fibers have other minima.
    intro a b
    refine (add_le_add (best _ (pick a ⊔ pick b) ?_)
      (best _ (pick a ⊓ pick b) ?_)).trans (hs _ _)
    · intro x hx
      rw [Pi.sup_apply, Pi.sup_apply, same a hx, same b hx]
    · intro x hx
      rw [Pi.inf_apply, Pi.inf_apply, same a hx, same b hx]

/-- The additional real coordinate records the comparison law's integral. -/
private abbrev Augmented (V : Type*) := ((V → Bool) → ℝ) × ℝ

/-- On this subspace prescribe the exact trace and the coefficient of
the additional coordinate. -/
private def initial (X : Set V) : Submodule ℝ (Augmented V) where
  carrier := {p | Reads X p.1}
  zero_mem' := fun _ _ _ => rfl
  add_mem' := by
    intro p q hp hq a b hab
    exact congrArg₂ (· + ·) (hp a b hab) (hq a b hab)
  smul_mem' := by
    intro c p hp a b hab
    exact congrArg (fun t => c * t) (hp a b hab)

/-- The prescribed values come from an existing linear functional, but
its unrestricted values need not obey the upper comparison. -/
private def prescription (L : Law V) : Augmented V →ₗ[ℝ] ℝ where
  toFun p := L.integral p.1 + p.2
  map_add' p q := by
    simp only [Prod.fst_add, Prod.snd_add, integral_add]
    ring
  map_smul' c p := by
    simp [integral_smul, mul_add]

/-- Positivity on this cone will give both a nonnegative law and the
desired submodular domination. -/
private def comparison (M : Law V) : PointedCone ℝ (Augmented V) where
  carrier := {p | ∃ H, Submodular H ∧ (∀ a, 0 ≤ p.1 a + H a) ∧ p.2 = M.integral H}
  zero_mem' := ⟨0, fun _ _ => le_rfl, fun _ => by simp, by simp [integral]⟩
  add_mem' := by
    rintro p q ⟨F,hF,hp,ep⟩ ⟨H,hH,hq,eq⟩
    refine ⟨F + H, ?_, ?_, ?_⟩
    · intro a b
      simp only [Pi.add_apply]
      linarith only [hF a b, hH a b]
    · intro a
      simp only [Prod.fst_add, Pi.add_apply]
      linarith only [hp a, hq a]
    · exact (congrArg₂ (· + ·) ep eq).trans (M.integral_add F H).symm
  smul_mem' := by
    rintro ⟨c,hc⟩ p ⟨F,hF,hp,ep⟩
    refine ⟨c • F, ?_, ?_, ?_⟩
    · intro a b
      simpa only [Pi.smul_apply, smul_eq_mul, mul_add] using
        mul_le_mul_of_nonneg_left (hF a b) hc
    · intro a
      change 0 ≤ c * p.1 a + c * F a
      rw [← mul_add]
      exact mul_nonneg hc (hp a)
    · change c * p.2 = _
      rw [ep, integral_smul]

/-- Positivity on the original subspace follows by partial minimization.
Since `F` is constant on each fiber, `F + H ≥ 0` survives this minimization. -/
private lemma initial_nonneg [Fintype V] (h : L.Below M X) (p : Augmented V)
    (hp : p ∈ initial X) (hc : p ∈ comparison M) : 0 ≤ prescription L p := by
  change Reads X p.1 at hp
  obtain ⟨H,hs,hn,he⟩ := hc
  obtain ⟨f,hf,sub,le,attain⟩ := minimize X hs
  have lower : 0 ≤ L.integral (p.1 + f) := by
    apply sum_nonneg
    intro i _
    obtain ⟨b,hb,eq⟩ := attain (L.bit i)
    apply mul_nonneg (L.pos i)
    rw [Pi.add_apply, ← hp _ _ hb, eq]
    exact hn b
  change 0 ≤ L.integral p.1 + p.2
  rw [he]
  rw [integral_add] at lower
  exact lower.trans (add_le_add le_rfl ((h f hf sub).trans (M.integral_mono le)))

/-- A constant shift clears the most negative value, and the second
coordinate can be cancelled exactly. This is the cofinality required
in Mathlib's M. Riesz extension theorem. -/
private lemma shift [Fintype V] (X : Set V) (M : Law V) (p : Augmented V) :
    ∃ q : initial X, q.val + p ∈ comparison M := by
  obtain ⟨a,_,ha⟩ := univ.exists_min_image p.1 univ_nonempty
  refine ⟨⟨(fun _ => -p.1 a, -p.2), fun _ _ _ => rfl⟩, 0, fun _ _ => le_rfl, ?_, ?_⟩
  · intro b
    change 0 ≤ -p.1 a + p.1 b + 0
    linarith only [ha b (mem_univ b)]
  · change -p.2 + p.2 = _
    simp [integral]

/-- Evaluate the positive extension at the point indicators. Reindex
the rows by a finite ordinal to keep the sample type in universe zero,
independently of the universe of vertices. -/
private theorem represent [Fintype V] (g : Augmented V →ₗ[ℝ] ℝ)
    (hg : ∀ F : (V → Bool) → ℝ, (∀ a, 0 ≤ F a) → 0 ≤ g (F, 0)) :
    ∃ N : Law V, ∀ F, N.integral F = g (F, 0) := by
  let atom (a b : V → Bool) : ℝ := if a = b then 1 else 0
  let e := (Fintype.equivFin (V → Bool)).symm
  let N : Law V :=
    { Ω := Fin (Fintype.card (V → Bool))
      finite := inferInstance
      bit := e
      w := fun i => g (atom (e i), 0)
      pos := fun i => hg _ fun b => by unfold atom; split <;> simp }
  refine ⟨N, fun F => ?_⟩
  have expand : (∑ a, F a • ((atom a, 0) : Augmented V)) = (F, 0) := by
    apply Prod.ext
    · funext b
      simp [Prod.fst_sum, atom, mul_ite]
    · simp [Prod.snd_sum]
  calc
    _ = ∑ a, g (atom a, 0) * F a :=
      Fintype.sum_equiv e _ _ (fun _ => rfl)
    _ = g (∑ a, F a • ((atom a, 0) : Augmented V)) := by
      rw [map_sum]
      exact sum_congr rfl fun a _ => by rw [map_smul, smul_eq_mul, mul_comm]
    _ = _ := congrArg g expand

/-- **Submodular lift**. Domination of two oriented traces on any
adhesion lets us extend the smaller trace exactly, with domination on
all vertices. On restricting to the current bag we recover `lem:lift`.
The support size, total mass and adhesion size are unrestricted. -/
theorem Below.lift [Fintype V] (h : L.Below M X) :
    ∃ N : Law V, N.AgreeOn L X ∧ N.Below M Set.univ := by
  obtain ⟨g, agree, pos⟩ := riesz_extension (comparison M)
    ((prescription L).toPMap (initial X)) (fun p => initial_nonneg h p p.property) (shift X M)
  have exactValue (F : (V → Bool) → ℝ) (hf : Reads X F) (t : ℝ) :
      g (F, t) = L.integral F + t := agree ⟨(F,t),hf⟩
  -- The cone contains all nonnegative tests with second coordinate zero.
  have positive (F : (V → Bool) → ℝ) (hf : ∀ a, 0 ≤ F a) : 0 ≤ g (F, 0) := by
    apply pos
    exact ⟨0, fun _ _ => le_rfl, fun a => by simpa using hf a, by simp [integral]⟩
  obtain ⟨N, reprN⟩ := represent g positive
  refine ⟨N, ?_, ?_⟩
  · intro F hf
    rw [reprN, exactValue F hf, add_zero]
  · -- Positivity at (-F, M(F)) is precisely the requested upper bound.
    intro F _ hs
    have inCone : ((0, M.integral F) : Augmented V) - (F,0) ∈ comparison M := by
      refine ⟨F, hs, fun a => ?_, by simp⟩
      simp
    have bound := pos _ inCone
    rw [map_sub, sub_nonneg, exactValue 0 (fun _ _ _ => rfl)] at bound
    rw [reprN]
    simpa [integral] using bound

/-- Both signs of a modular test are submodular, so an inequality
in submodular order gives equality on it. -/
lemma Below.modular (h : L.Below M X) (hf : Reads X F)
    (hm : ∀ a b, F (a ⊔ b) + F (a ⊓ b) = F a + F b) :
    L.integral F = M.integral F := by
  have neg : Submodular (-F) := by
    intro a b
    simp only [Pi.neg_apply]
    linarith only [hm a b]
  have hf' : Reads X (-F) := fun a b hab => congrArg Neg.neg (hf a b hab)
  refine le_antisymm (h F hf fun a b => (hm a b).le) ?_
  simpa [integral, mul_neg, sum_neg_distrib] using h (-F) hf' neg

lemma Below.mass (h : L.Below M X) : L.mass = M.mass := by
  simpa [Law.mass, integral] using h.modular (F := fun _ => 1)
    (fun _ _ _ => rfl) (fun _ _ => rfl)

lemma Below.oneMass (h : L.Below M X) {x : V} (hx : x ∈ X) :
    L.oneMass x = M.oneMass x := by
  let F (a : V → Bool) : ℝ := if a x then 1 else 0
  have hf : Reads X F := fun _ _ hab => by simp only [F, hab hx]
  have hm (a b : V → Bool) : F (a ⊔ b) + F (a ⊓ b) = F a + F b := by
    simp only [F, Pi.sup_apply, Pi.inf_apply]
    rcases Bool.eq_false_or_eq_true (a x) with h₁ | h₁ <;>
      rcases Bool.eq_false_or_eq_true (b x) with h₂ | h₂ <;>
      norm_num [h₁,h₂,max_def,min_def]
  simpa [Law.oneMass, integral, F, mul_ite] using h.modular hf hm

/-- Pair disagreement is submodular. The two directed implications are
also preserved, by combining this inequality with equality of one-masses. -/
lemma Below.cost (h : L.Below M X) {x y : V} (hx : x ∈ X) (hy : y ∈ X) :
    L.cost x y ≤ M.cost x y := by
  let F (a : V → Bool) : ℝ := if a x = a y then 0 else 1
  have hf : Reads X F := fun _ _ hab => by simp only [F, hab hx, hab hy]
  have hs : Submodular F := by
    intro a b
    simp only [F, Pi.sup_apply, Pi.inf_apply]
    rcases Bool.eq_false_or_eq_true (a x) with h₁ | h₁ <;>
      rcases Bool.eq_false_or_eq_true (b x) with h₂ | h₂ <;>
      rcases Bool.eq_false_or_eq_true (a y) with h₃ | h₃ <;>
      rcases Bool.eq_false_or_eq_true (b y) with h₄ | h₄ <;>
      norm_num [h₁,h₂,h₃,h₄,max_def,min_def]
  simpa [Law.cost, integral, F, mul_ite] using h F hf hs

/-- A rowwise implication on the reference law continues to hold on
every positive-weight row of the lifted law. -/
theorem Below.implication (h : L.Below M X) {x y : V} (hx : x ∈ X) (hy : y ∈ X)
    (rise : ∀ j, 0 < M.w j → M.bit j x = true → M.bit j y = true)
    (i : L.Ω) (hi : 0 < L.w i) (hit : L.bit i x = true) : L.bit i y = true := by
  apply L.saturated _ i hi hit
  rw [h.oneMass hy, h.oneMass hx]
  apply (h.cost hx hy).trans
  unfold Law.cost Law.oneMass
  rw [← sum_sub_distrib]
  apply sum_le_sum
  intro j _
  rcases (M.pos j).eq_or_lt with hw | hw
  · simp [← hw]
  have inc := rise j hw
  cases e : M.bit j x <;> cases f : M.bit j y <;> simp [e,f] at inc ⊢

#print axioms Below.mono
#print axioms Below.trans
#print axioms AgreeOn.below
#print axioms integral_add
#print axioms integral_smul
#print axioms integral_mono
#print axioms Below.lift
#print axioms Below.modular
#print axioms Below.mass
#print axioms Below.oneMass
#print axioms Below.cost
#print axioms Below.implication

end GNRS.Assembly.Law
