import Proofs.Combinatorics.GNRSAssemblyRefreshRows
import Proofs.Combinatorics.GNRSAssemblyRefreshData
import Proofs.Combinatorics.GNRSAssemblyRefreshBranch

/-!
# Transition matrices of the prepared separator sampler

Fix the sign throughout a transition. The first draw preserves the
station pattern, and outside the updated slots it preserves the full
state. The second draw averages the threshold inside its station
interval for every index. Refreshing even the free indices is allowed,
since it preserves both the input bits and the marginal. Each step of
a frozen index after its launch consists of the interval draw alone.
-/

noncomputable section
namespace GNRS.Assembly.Refresh
open Finset
open scoped Classical

variable {V : Type*} [Fintype V] {m : ℕ}

namespace Grid

/-- At fixed sign the state consists of an index and a threshold. -/
abbrev State (g : Grid) (m : ℕ) := Fin m × g.atoms

/-- Unnormalized weights. The final law divides by `2m` when combining
the signs. -/
def weight (g : Grid) (m : ℕ) (s : g.State m) := g.w s.2

/-- The observed labeling of the whole graph. -/
def label (g : Grid) (f : Fin m → V → ℝ) (s : g.State m) (x : V) : Bool :=
  decide (s.2.val < f s.1 x)

/-- Exactness of the common threshold quadrature for a slot table. -/
def Exact (g : Grid) (f : Fin m → V → ℝ) : Prop :=
  ∀ i x, g.Realizes (f i x)

variable (g : Grid)

/-- A scalar sweep on the *same* threshold table at every slot. -/
def sweep (f : V → ℝ) : Law V where
  Ω := g.atoms
  finite := inferInstance
  w t := g.w t
  pos t := (g.pos t t.property).le
  bit t x := decide (t.val < f x)

omit [Fintype V] in
theorem exact_sweep {f : V → ℝ} (hf : ∀ x, g.Realizes (f x)) :
    (g.sweep f).Sweep g.M f := by
  refine ⟨(sum_coe_sort g.atoms g.w).trans g.total, ?_, ?_⟩
  · intro x
    change (∑ t : g.atoms, if decide (t.val < f x) then g.w t else 0) = _
    have hx := hf x
    unfold Realizes at hx
    simp only [bit, mul_ite, mul_one, mul_zero] at hx
    simpa only [decide_eq_true_eq] using
      (sum_coe_sort g.atoms fun t => if t < f x then g.w t else 0).trans hx
  · intro t _ x _ y _ hxy htx
    exact decide_eq_true ((of_decide_eq_true htx).trans_le hxy)

/-- The tag held fixed during the first draw. For updated slots record
only station bits. Otherwise record the entire state as well. -/
def tag (X : Set V) (U : Finset (Fin m)) (f : Fin m → V → ℝ) (s : g.State m) :
    Option (g.State m) × (X → Bool) :=
  (if s.1 ∈ U then none else some s, fun x => g.label f s x)

/-- Equality of oriented traces for the updated group gives equality
of the whole table of tags. Off the group this is pointwise equality. -/
lemma tag_mass {X : Set V} {U : Finset (Fin m)} {f f' : Fin m → V → ℝ}
    (step : Slots.Averaged X U f f') (hf : g.Exact f) (hg : g.Exact f')
    (c : Option (g.State m) × (X → Bool)) :
    mass univ (g.weight m) (g.tag X U f) c = mass univ (g.weight m) (g.tag X U f') c := by
  let H (a : V → Bool) := if ((none : Option (g.State m)), fun x : X => a x) = c then
      (1 : ℝ) else 0
  have reads : Law.Reads X H := by
    intro a b eq
    have he : (fun x : X => a x) = fun x : X => b x := funext fun x => eq x.property
    unfold H
    rw [he]
  -- Write each mass as a sum over its slot indices.
  let test (v : Fin m → V → ℝ) (i : Fin m) :=
    ∑ t : g.atoms, if g.tag X U v (i,t) = c then g.w t else 0
  have within (v : Fin m → V → ℝ) (i : Fin m) (hi : i ∈ U) :
      test v i = (g.sweep (v i)).integral H := by
    change _ = ∑ t : g.atoms, g.w t * H (fun x => decide (t.val < v i x))
    simp [test, tag, hi, label, H, mul_ite]
  obtain ⟨off, ord, b, _, same, mean⟩ := step
  have group : ∑ i ∈ U, test f i = ∑ i ∈ U, test f' i := by
    rw [sum_congr rfl (within f), sum_congr rfl (within f')]
    apply (Law.average_trace U f (f' b) ord mean (fun i => g.sweep (f i)) _
      (fun i _ => g.exact_sweep (hf i)) (g.exact_sweep (hg b)) H reads).trans
    symm
    apply Law.average_trace U f' (f' b) _ _ (fun i => g.sweep (f' i)) _
      (fun i _ => g.exact_sweep (hg i)) (g.exact_sweep (hg b)) H reads
    · intro i hi j hj x hx y hy lt
      rw [same j hj x hx, same j hj y hy, ← same i hi x hx, ← same i hi y hy]
      exact lt.le
    · intro x hx
      rw [sum_congr rfl (fun i hi => same i hi x hx), sum_const, nsmul_eq_mul]
  have outside : ∑ i ∈ univ \ U, test f i = ∑ i ∈ univ \ U, test f' i := by
    refine sum_congr rfl fun i hi => ?_
    simp only [test, tag, label, off i (mem_sdiff.mp hi).2]
    rfl
  rw [mass, mass, sum_filter, sum_filter, Fintype.sum_prod_type, Fintype.sum_prod_type]
  exact (sum_sdiff (subset_univ U) (f := test f)).symm.trans
    ((congrArg₂ (· + ·) outside group).trans (sum_sdiff (subset_univ U)))

/-- A valid first operation preserves the station bits and is the
identity on each state outside U. -/
structure First (X : Set V) (U : Finset (Fin m)) (f f' : Fin m → V → ℝ)
    (K : Kernel (g.weight m)) : Prop where
  same : ∀ a b, K.p a b ≠ 0 → ∀ x ∈ X, g.label f' b x = g.label f a x
  off : ∀ a : g.State m, a.1 ∉ U → ∀ H, K.act H a = H a

/-- Realize the first draw by conditional sampling on the tags. -/
theorem first {X : Set V} {U : Finset (Fin m)} {f f' : Fin m → V → ℝ}
    (step : Slots.Averaged X U f f') (hf : g.Exact f) (hg : g.Exact f') :
    ∃ K : Kernel (g.weight m), g.First X U f f' K := by
  have pos : ∀ s ∈ univ, 0 < g.weight m s := fun s _ => g.pos s.2 s.2.property
  have rd := redraw pos (g.tag_mass step hf hg)
  let K : Kernel (g.weight m) := {
    p := fun s => draw univ (g.weight m) (g.tag X U f') (g.tag X U f s)
    pos := fun a b => rd.nonneg a (mem_univ _) b (mem_univ _)
    total := fun a => rd.normalized a (mem_univ _)
    keep := fun b => rd.conserved b (mem_univ _) }
  have tags (a b) (hp : K.p a b ≠ 0) : g.tag X U f' b = g.tag X U f a :=
    rd.agree a (mem_univ _) b (mem_univ _) hp
  refine ⟨K, fun a b hp x hx => congrFun (congrArg Prod.snd (tags a b hp)) ⟨x,hx⟩, ?_⟩
  intro a ha H
  calc
    _ = ∑ b, K.p a b * H a := by
      refine sum_congr rfl fun b _ => ?_
      by_cases hz : K.p a b = 0
      · rw [hz, zero_mul, zero_mul]
      have he := congrArg Prod.fst (tags a b hz)
      by_cases hb : b.1 ∈ U
      · simp [tag, hb, ha] at he
      · simp [tag, hb, ha] at he
        rw [he]
    _ = H a := by rw [← sum_mul, K.total, one_mul]

/-- Second draw. An index stays fixed and the threshold is refreshed
between its consecutive levels at the station. -/
def interval (P : Fin m → Finset ℝ) : Kernel (g.weight m) where
  p a b := if a.1 = b.1 then g.step (P a.1) a.2 b.2 else 0
  pos a b := by
    split
    · exact draw_nonneg g.pos b.2.property
    · exact le_rfl
  total a := by
    rw [Fintype.sum_prod_type, sum_comm]
    simp only [sum_ite_eq, mem_univ, ite_true]
    exact (sum_coe_sort g.atoms (g.step (P a.1) a.2)).trans
      (draw_sum (tag := pattern (P a.1)) (mass_pos g.pos a.2.property))
  keep b := by
    rw [Fintype.sum_prod_type, sum_comm]
    simp only [mul_ite, mul_zero, sum_ite_eq',
      mem_univ, ite_true]
    exact (sum_coe_sort g.atoms (fun t => g.w t * g.step (P b.1) t b.2)).trans
      (transport (src := pattern (P b.1)) (tag := pattern (P b.1)) g.pos (fun _ => rfl)
        b.2.property)

/-- Evaluation on one fixed index is exactly `Grid.average` on that
column. Values at the other indices are irrelevant. -/
theorem interval_act (P : Fin m → Finset ℝ) (H : g.State m → ℝ)
    (i : Fin m) (f : ℝ → ℝ) (hf : ∀ u : g.atoms, H (i,u) = f u) (t : g.atoms) :
    (g.interval P).act H (i,t) = g.average (P i) f t := by
  rw [Kernel.act, Fintype.sum_prod_type, sum_comm]
  simp only [interval, ite_mul, zero_mul,
    sum_ite_eq, mem_univ, ite_true, hf]
  exact sum_coe_sort g.atoms (fun u => g.step (P i) t u * f u)

/-- The finite set of distinct levels at X for each signed slot. -/
def levels (X : Set V) (f : Fin m → V → ℝ) (i : Fin m) : Finset ℝ :=
  X.toFinite.toFinset.image (f i)

lemma interval_same (X : Set V) (f : Fin m → V → ℝ) (a b : g.State m)
    (hp : (g.interval (levels X f)).p a b ≠ 0) :
    ∀ x ∈ X, g.label f b x = g.label f a x := by
  obtain ⟨i,t⟩ := a
  obtain ⟨j,u⟩ := b
  change (if i = j then g.step (levels X f i) t u else 0) ≠ 0 at hp
  by_cases he : i = j
  · subst j
    rw [ite_eq_left rfl] at hp
    intro x hx
    have same := draw_support hp
    have h : f i x ∈ levels X f i := mem_image_of_mem _ ((X.toFinite.mem_toFinset).mpr hx)
    have eq : (u.val < f i x) ↔ t.val < f i x := by
      simpa [pattern, h] using congrArg (fun A => f i x ∈ A) same
    simp [label, eq]
  · exact (hp (ite_eq_right he)).elim

/-- Composing the two draws preserves every input bit. -/
lemma first_interval_same {X : Set V} {U : Finset (Fin m)}
    {f f' : Fin m → V → ℝ} {B : Kernel (g.weight m)}
    (firstStep : g.First X U f f' B) (a b : g.State m)
    (hp : (B.chain (g.interval (levels X f'))).p a b ≠ 0) :
    ∀ x ∈ X, g.label f' b x = g.label f a x := by
  intro x hx
  by_contra bad
  apply hp
  refine sum_eq_zero fun c _ => ?_
  by_cases h : B.p a c = 0
  · exact mul_eq_zero.mpr (.inl h)
  refine mul_eq_zero.mpr (.inr ?_)
  by_contra h'
  exact bad ((g.interval_same X f' c b h' x hx).trans (firstStep.same a c h x hx))

#print axioms exact_sweep
#print axioms tag_mass
#print axioms first
#print axioms interval
#print axioms interval_act
#print axioms interval_same
#print axioms first_interval_same
end Grid
end GNRS.Assembly.Refresh
