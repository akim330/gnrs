import Proofs.Combinatorics.GNRSAssemblyRuns

/-!
# Finite simultaneous draws for the active runs of §7

We may share the same partition and part bits between all launches
of one scale. Each tested inequality sees just one draw. Take the
finite product over all scales that can occur, using zero weights
without dividing by them. A side consists of the parts with bit false.
Distance to its union with the launch input is a contraction on the
whole host and vanishes on that input.
-/

noncomputable section
namespace GNRS.Assembly
open Runs Finset Metric
open scoped Classical

variable {V : Type*} {d : V → V → ℝ} {h : V → ℝ} {r α π : ℝ}

/-- Sampling whole prepared laws retains the exact height differences
and the upper bound. All coordinates of the mixture are shared. -/
theorem Fits.average {I : Type} [Fintype I] (w : I → ℝ) (pos : ∀ i, 0 ≤ w i)
    (one : ∑ i, w i = 1) (L : I → Law V) (fits : ∀ i, Fits d h (L i)) :
    Fits d h (Sampling.mixture w pos (fun _ => id) L) := by
  have mass (x) : (Sampling.mixture w pos (fun _ => id) L).oneMass x =
      ∑ i, w i * (L i).oneMass x := by
    simp only [Law.oneMass, Sampling.mixture, Function.comp_apply, id_eq,
      mul_sum, mul_ite, mul_zero]
    erw [Fintype.sum_sigma]
    rfl
  constructor
  · intro x y
    rw [mass,mass,← sum_sub_distrib]
    simp_rw [← mul_sub,fun i => (fits i).height x y,← sum_mul,one,one_mul]
  · intro x y
    rw [Sampling.cost_mixture]
    calc
      _ ≤ ∑ i, w i * d x y := sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left ((fits i).upper x y) (pos i)
      _ = _ := by rw [← sum_mul,one,one_mul]

namespace Draws

/-- Joint distribution of a finite family of finite tables.
The last assertion is the marginal identity for every real test. -/
theorem product {I : Type} [Fintype I] {Ω : I → Type} [∀ i, Fintype (Ω i)]
    (p : ∀ i, Ω i → ℝ) (pos : ∀ i a, 0 ≤ p i a) (one : ∀ i, ∑ a, p i a = 1) :
    ∃ w : ((i : I) → Ω i) → ℝ, (∀ t, 0 ≤ w t) ∧ (∑ t, w t = 1) ∧
      ∀ i (F : Ω i → ℝ), ∑ t, w t * F (t i) = ∑ a, p i a * F a := by
  refine ⟨fun t => ∏ j, p j (t j), fun t => prod_nonneg (fun j _ => pos j _),?_,?_⟩
  · rw [← Fintype.prod_sum p]
    simp [one]
  intro i F
  let test (j : I) (a : Ω j) := if eq : j = i then F (eq ▸ a) else 1
  have eval (t : ∀ i, Ω i) : ∏ j, test j (t j) = F (t i) := by
    rw [prod_eq_single_of_mem i (mem_univ _) (fun j _ hj => by simp [test,hj])]
    simp [test]
  simp_rw [← eval,← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun j a => p j a * test j a)]
  rw [prod_eq_single_of_mem i (mem_univ _) (fun j _ hj => by simp [test,hj,one])]
  simp [test]

/-- Uniform bits, with a small index type even when the vertices
live in a higher universe. -/
def coins {m : ℕ} (_ : Fin m → Bool) : ℝ := ∏ _ : Fin m, (1/2 : ℝ)

lemma coins_one (m : ℕ) : ∑ b : Fin m → Bool, coins b = 1 := by
  unfold coins
  rw [← Fintype.prod_sum (fun (_ : Fin m) (_ : Bool) => (1/2 : ℝ))]
  norm_num

/-- A specified one and zero on distinct coordinates cost exactly
one quarter. Coordinates outside this pair are unrestricted. -/
lemma coins_pair {m : ℕ} (i j : Fin m) (ne : i ≠ j) :
    (∑ b : Fin m → Bool, if b i = true ∧ b j = false then coins b else 0) = 1/4 := by
  let p (t : Fin m) (s : Bool) : ℝ :=
    if (t = i → s = true) ∧ (t = j → s = false) then 1/2 else 0
  have event (b : Fin m → Bool) : ∏ t, p t (b t) =
      if b i = true ∧ b j = false then coins b else 0 := by
    by_cases good : b i = true ∧ b j = false
    · rw [ite_eq_left good]
      exact prod_congr rfl fun t _ => ite_eq_left ⟨fun eq => eq.symm ▸ good.1,fun eq => eq.symm ▸ good.2⟩
    rw [ite_eq_right good]
    rcases not_and_or.mp good with bad | bad
    · exact prod_eq_zero (mem_univ i) (by simp [p,bad])
    · exact prod_eq_zero (mem_univ j) (by simp [p,bad])
  simp_rw [← event]
  rw [← Fintype.prod_sum p,← prod_subset (subset_univ ({i,j} : Finset _)) (by
    intro t _ ht
    simp only [mem_insert,mem_singleton,not_or] at ht
    norm_num [p,ht.1,ht.2]),prod_pair ne]
  norm_num [p,ne,ne.symm]

#print axioms Fits.average
#print axioms product
#print axioms coins_one
#print axioms coins_pair

/-- A successful row for the ordered pair covers the second endpoint
and avoids the closed ball about the first. -/
def Hit (d : V → V → ℝ) (r : ℝ) (x y : V) (Z : Set V) : Prop :=
  y ∈ Z ∧ ∀ z, d x z ≤ r → z ∉ Z

/-- Random marked parts at a single scale. The witness type is small
because the bits are indexed by vertex numbers. -/
theorem marked [Fintype V] (pad : Padding d α π) (hr : 0 < r) :
    ∃ (Ω : Type) (_ : Fintype Ω) (w : Ω → ℝ) (Z : Ω → Set V),
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ ∀ x y, r < d x y →
        π / 4 ≤ ∑ i, w i * (if Hit d (α*r) x y (Z i) then 1 else 0) := by
  obtain ⟨Ω,fin,w,label,pos,one,diam,good⟩ := pad r hr
  let m := Fintype.card V
  let num (i : Ω) (x : V) : Fin m := Fintype.equivFin V (label i x)
  let side (i : Ω) (b : Fin m → Bool) := {x | b (num i x) = false}
  have cp (b : Fin m → Bool) : 0 ≤ coins b := prod_nonneg (fun _ _ => by norm_num)
  refine ⟨Ω × (Fin m → Bool),inferInstance,fun t => w t.1 * coins t.2,
    fun t => side t.1 t.2,fun t => mul_nonneg (pos _) (cp _),?_,?_⟩
  · rw [Fintype.sum_prod_type]
    simp only [← mul_sum,coins_one,mul_one,one]
  intro x y far
  obtain ⟨rows,mass,padded⟩ := good x
  rw [Fintype.sum_prod_type]
  apply (div_le_div_of_nonneg_right mass (by norm_num : (0:ℝ) ≤ 4)).trans
  rw [Finset.sum_div]
  refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg (subset_univ rows) ?_)
  · intro i hi
    have ne : num i x ≠ num i y := fun eq =>
      far.not_ge (diam i x y ((Fintype.equivFin V).injective eq))
    rw [← mul_one_div,← coins_pair _ _ ne,mul_sum]
    apply sum_le_sum
    intro b _
    by_cases event : b (num i x) = true ∧ b (num i y) = false
    · have hit : Hit d (α*r) x y (side i b) := by
        refine ⟨event.2,?_⟩
        intro z hz
        have eq : num i z = num i x := congrArg (Fintype.equivFin V) (padded i hi z hz)
        simp [side,eq,event.1]
      rw [ite_eq_left event,ite_eq_left hit,mul_one]
    rw [ite_eq_right event,mul_zero]
    exact mul_nonneg (mul_nonneg (pos i) (cp b)) (by split <;> norm_num)
  · intro i _ _
    exact sum_nonneg fun b _ => mul_nonneg (mul_nonneg (pos i) (cp b)) (by split <;> norm_num)

/-- A common finite experiment at all relevant dyadic exponents.
Only the marginal at the tested scale enters the estimate. -/
theorem simultaneous [Fintype V] (pad : Padding d α π) (J : Finset ℤ)
    {ε : ℝ} (he : 0 < ε) :
    ∃ (Ω : Type) (_ : Fintype Ω) (w : Ω → ℝ) (Z : Ω → ℤ → Set V),
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ ∀ z ∈ J, ∀ x y, ε * 2^z < d x y →
        π / 4 ≤ ∑ i, w i * (if Hit d (α*(ε*2^z)) x y (Z i z) then 1 else 0) := by
  choose Ω fin p side pos one good using fun z : J =>
    marked pad (by positivity : 0 < ε * 2^z.val)
  obtain ⟨w,nn,mass,test⟩ := product p pos one
  let Z (t : ∀ z, Ω z) (z : ℤ) := if hz : z ∈ J then side ⟨z,hz⟩ (t ⟨z,hz⟩) else ∅
  refine ⟨∀ z, Ω z,_,w,Z,nn,mass,?_⟩
  intro z hz x y far
  let j : J := ⟨z,hz⟩
  have e := test j (fun a => if Hit d (α*(ε*2^z)) x y (side j a) then 1 else 0)
  simp only [Z,dite_eq_left hz]
  exact (good j x y far).trans e.ge

#print axioms marked
#print axioms simultaneous

/-- Distance to the union of the marked side and the input. Using
the whole union avoids any special case for an empty marked side. -/
lemma hit_gap [PseudoMetricSpace V] {S Z : Set V} {x y : V}
    (away : Away dist S x r) (hit : Hit dist r x y Z) :
    r ≤ |infDist x (S ∪ Z) - infDist y (S ∪ Z)| := by
  have hy : y ∈ S ∪ Z := Or.inr hit.1
  rw [infDist_zero_of_mem hy,sub_zero,abs_of_nonneg infDist_nonneg]
  apply (le_infDist (show (S ∪ Z).Nonempty from ⟨y,hy⟩)).mpr
  intro z hz
  rcases hz with hs | hz
  · exact away z hs
  · exact le_of_not_gt fun lt => hit.2 z lt.le hz

#print axioms hit_gap
end Draws

namespace Slots
open SimpleGraph Problem Draws

/-- The uniform in-bag factor for the run law. -/
def runFactor (k : ℕ) (α π ε : ℝ) : ℝ :=
  π * α * ε / (4 * ((runCount k : ℝ) * (runCount k - 1)))

lemma runFactor_pos (k : ℕ) {ε : ℝ} (ha : 0 < α) (hp : 0 < π) (he : 0 < ε) :
    0 < runFactor k α π ε := by
  have count : 1 < (runCount k : ℝ) := by exact_mod_cast runCount_gt k
  have bound := sub_pos.mpr count
  unfold runFactor
  positivity

/-- Average the gain on a successful row. This uses no independence
between the prepared laws and their corresponding marked sides. -/
private lemma average_gain (k : ℕ) {I : Type} [Fintype I] (w : I → ℝ)
    (pos : ∀ i, 0 ≤ w i) (L : I → Law V) (x y : V) {ε s l : ℝ}
    (hs : 0 < s) (ha : 0 < α) (hp : 0 < π) (he : 0 < ε) (hi : l < 2 * s)
    (good : I → Prop) (mass : π / 4 ≤ ∑ i, w i * (if good i then 1 else 0))
    (keep : ∀ i, good i → 2 * (α * (ε * s)) /
      ((runCount k : ℝ) * (runCount k - 1)) ≤ (L i).cost x y) :
    runFactor k α π ε * l ≤ (Sampling.mixture w pos (fun _ => id) L).cost x y := by
  have count : 1 < (runCount k : ℝ) := by exact_mod_cast runCount_gt k
  have bound := sub_pos.mpr count
  let c := 2 * (α * (ε * s)) / ((runCount k : ℝ) * (runCount k - 1))
  rw [Sampling.cost_mixture]
  calc
    _ ≤ runFactor k α π ε * (2*s) :=
      mul_le_mul_of_nonneg_left hi.le (runFactor_pos k ha hp he).le
    _ = π / 4 * c := by unfold runFactor c; rw [← div_div]; ring
    _ ≤ (∑ i, w i * (if good i then 1 else 0)) * c :=
      mul_le_mul_of_nonneg_right mass (by unfold c; positivity)
    _ ≤ _ := by
      rw [sum_mul]
      apply sum_le_sum
      intro i _
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (pos i)
      by_cases ok : good i
      · rw [ite_eq_left ok,one_mul]
        exact keep i ok
      · rw [ite_eq_right ok,zero_mul]
        exact (L i).nonneg x y

/-- The active-run law of §7, directly from padding. No prepared
tables, random law, or reservation schedule is assumed. The slot
count is fixed before the host, and all pairs use this single law. -/
theorem frozen [Fintype V] {G : SimpleGraph V} {l : V → V → ℝ} {k n : ℕ} {ε : ℝ}
    (T : Decomposition G n) (P : Pieces T k) (gc : G.Connected) (hl : Lengths G l)
    (hh : ∀ x y, |h x - h y| ≤ distance G l x y)
    (pad : Padding (distance G l) α π) (ha : 0 < α) (ha' : α ≤ 1) (hp : 0 < π)
    (he : 0 < ε) (he' : ε < 1) :
    ∃ L : Law V, Fits (distance G l) h L ∧
      T.Frozen (distance G l) L.cost ε (runFactor k α π ε) := by
  let _ := hl.metric gc
  let d := distance G l
  choose scales _ iffOn using T.active_scales P (geodesic_distance hl gc)
  let J := univ.biUnion scales
  obtain ⟨Ω,fin,w,Z,pos,one,good⟩ := simultaneous pad J he
  -- A different input is allowed at each launch. Only the random
  -- marked parts are shared across launches at the same scale.
  let v (i : Ω) (b : Fin (n+1)) (z : ℤ) (x : V) := infDist x (T.input b ∪ Z i z)
  have vanish (i b z) (_ : Active d (T.input b) (2^z)) (x) (hx : x ∈ T.input b) :
      v i b z x = 0 := infDist_zero_of_mem (Or.inl hx)
  have lip (i b z) (_ : Active d (T.input b) (2^z)) (x y) :
      |v i b z x - v i b z y| ≤ d x y := by
    rw [← Real.dist_eq]
    exact (lipschitz_infDist_pt (s := T.input b ∪ Z i z)).dist_le_mul x y |>.trans
      (by simp [d]; exact le_rfl)
  choose L fit keep using fun i => runs T P gc hl hh (v i) (vanish i) (lip i)
  refine ⟨_,Fits.average w pos one L fit,?_⟩
  intro b z active x hx y hy lo hi S away
  have mem : z ∈ J := mem_biUnion.mpr ⟨b,mem_univ _,(iffOn b z).mpr active⟩
  have scale : 0 < (2:ℝ)^z := by positivity
  have count : 1 < (runCount k : ℝ) := by exact_mod_cast runCount_gt k
  have denom : 0 ≤ (runCount k : ℝ) * (runCount k - 1) :=
    mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr count.le)
  have ordered (p) (pm : p ∈ T.bag b) (q) (qm : q ∈ T.bag b)
      (low : (2:ℝ)^z ≤ d p q) (high : d p q < 2 * 2^z)
      (out : Away d S p (ε * 2^z)) :
      runFactor k α π ε * d p q ≤ (Sampling.mixture w pos (fun _ => id) L).cost p q := by
    have far : ε * 2^z < d p q := (mul_lt_of_lt_one_left scale he').trans_le low
    apply average_gain k w pos L p q scale ha hp he high
      (fun i => Hit d (α * (ε * 2^z)) p q (Z i z)) (good z mem p q far)
    intro i hit
    have out' : Away dist S p (α * (ε * 2^z)) :=
      fun t ht => (mul_le_of_le_one_left (mul_nonneg he.le scale.le) ha').trans (out t ht)
    have gap := hit_gap out' (Z := Z i z) (y := q) hit
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left gap (by norm_num : (0:ℝ) ≤ 2))
      denom).trans (keep i b z active p pm q qm)
  rcases away with ax | ay
  · exact ordered x hx y hy lo hi ax
  · rw [hl.dist_symm gc x y,Law.symm _ x y]
    rw [hl.dist_symm gc x y] at lo hi
    exact ordered y hy x hx lo hi ay

#print axioms runFactor_pos
#print axioms frozen
end Slots
end GNRS.Assembly
