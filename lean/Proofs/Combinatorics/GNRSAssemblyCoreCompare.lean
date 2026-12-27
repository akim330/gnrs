import Proofs.Combinatorics.GNRSAssemblyCoreSweep
import Proofs.Combinatorics.GNRSAssemblyCorePass

/-!
# Short-list comparison on an adhesion

This is `lem:compare` of §7 of `Papers/gnrs-article.tex`. The incoming
random sweep enters only through its average oriented law `L`: its
one-masses and the flatness estimate on the adhesion. Assign each pattern
one perturbation obtained by extending its directed separation margin
to the whole metric space. Normalize at the basepoint, and pair each
perturbation with its negative.

The plus sweep covers the assigned pattern. The signs taken together
preserve the modular data, so `below_of_patterns` gives domination after
adjoining the requisite copies of the mean sweep. All laws below use
the same cutoff. The conclusion is multiplied through by the number
of signed slots to keep the statement free of denominators.
-/

noncomputable section
namespace GNRS.Assembly.Law

open Finset
open scoped Classical

variable {V : Type*} {X : Set V} {L : Law V} {u : V → ℝ} {r δ : ℝ}

/-- Bounded perturbation normalized at a fixed basepoint. -/
def Perturbation [PseudoMetricSpace V] (δ : ℝ) (o : V) (e : V → ℝ) : Prop :=
  e o = 0 ∧ ∀ x y, |e x - e y| ≤ 4 * δ * dist x y

/-- The upper bound `eq:flat` on one adhesion. -/
def Flat [PseudoMetricSpace V] (L : Law V) (X : Set V) (u : V → ℝ) (δ : ℝ) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, L.cost x y ≤ max |u x - u y| (2 * δ * dist x y)

lemma patternMass_nonneg (L : Law V) (X : Set V) (a : V → Bool) :
    0 ≤ L.patternMass X a := sum_nonneg fun i _ => by split; exact L.pos i; exact le_rfl

section Geometry

variable [Fintype V] [PseudoMetricSpace V]

omit [Fintype V] in
/-- A positive pattern mass and `eq:flat` bound the directed margin.
In the steep case a negative mean gap would force zero mass. -/
private lemma margin (hδ : 0 ≤ δ) (one : ∀ x ∈ X, L.oneMass x = r + u x)
    (flat : L.Flat X u δ) {a : V → Bool} (ha : 0 < L.patternMass X a)
    {x y : V} (hx : x ∈ X) (hy : y ∈ X) (ax : a x = true) (ay : a y = false) :
    L.patternMass X a ≤ u x - u y + 4 * δ * dist x y := by
  have price := L.twice_patternMass_le hx hy ax ay
  rw [one x hx, one y hy] at price
  have nn := mul_nonneg hδ (dist_nonneg (x := x) (y := y))
  rcases le_total (2 * δ * dist x y) |u x - u y| with steep | small
  · have cost := (flat x hx y hy).trans_eq (max_eq_left steep)
    rcases le_total (u y) (u x) with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)] at cost
      linarith only [price, cost, nn]
    · rw [abs_of_nonpos (sub_nonpos.mpr h)] at cost
      linarith only [price, cost, ha]
  · have cost := (flat x hx y hy).trans_eq (max_eq_right small)
    linarith only [price, cost, (abs_le.mp small).1, nn]

/-- Extend the gap of one off-chain pattern to a globally Lipschitz
function. Both the empty and the full pattern lie on the chain. -/
private theorem cover_pattern (o : V) (hδ : 0 ≤ δ)
    (one : ∀ x ∈ X, L.oneMass x = r + u x) (flat : L.Flat X u δ) (a : V → Bool) :
    ∃ e : V → ℝ, Perturbation δ o e ∧
      (¬ Nested X u a → ∀ P : Law V, P.Sweep r (u + e) →
        L.patternMass X a ≤ P.patternMass X a) := by
  by_cases useful : ¬ Nested X u a ∧ 0 < L.patternMass X a
  case neg =>
    refine ⟨0, ⟨rfl, fun x y => by simp; positivity⟩, fun bad P _ => ?_⟩
    exact (le_of_not_gt fun h => useful ⟨bad,h⟩).trans (P.patternMass_nonneg _ _)
  obtain ⟨bad,pos⟩ := useful
  unfold Nested at bad
  push Not at bad
  obtain ⟨i,hi,j,hj,_,ai,aj⟩ := bad
  let s := X.toFinset.filter (fun x => a x = true)
  let cone (x v : V) := L.patternMass X a - u x - 4 * δ * dist x v
  have opt (v : V) : ∃ x ∈ s, ∀ y ∈ s, cone y v ≤ cone x v :=
    s.exists_max_image (fun x => cone x v) ⟨i, mem_filter.mpr ⟨Set.mem_toFinset.mpr hi,ai⟩⟩
  choose pick mem best using opt
  let f (v : V) := cone (pick v) v
  let e (v : V) := f v - f o
  have lip (x y : V) : e x - e y ≤ 4 * δ * dist x y := by
    have b := best y (pick x) (mem x)
    have t := mul_le_mul_of_nonneg_left (dist_triangle (pick x) x y) (by positivity : 0 ≤ 4 * δ)
    unfold cone at b
    unfold e f cone
    linarith only [b,t]
  refine ⟨e, ⟨sub_self _, fun x y => abs_sub_le_iff.mpr ⟨lip x y, ?_⟩⟩, fun _ P hp => ?_⟩
  · rw [dist_comm]
    exact lip y x
  · apply hp.gap ⟨i,hi,ai⟩ ⟨j,hj,Bool.eq_false_iff.mpr aj⟩
    intro x hx y hy ax ay
    have lower := best x x (mem_filter.mpr ⟨Set.mem_toFinset.mpr hx,ax⟩)
    obtain ⟨hy',ay'⟩ := mem_filter.mp (mem y)
    have upper := margin hδ one flat pos (Set.mem_toFinset.mp hy') hy ay' ay
    simp only [cone, dist_self, mul_zero] at lower
    simp only [Pi.add_apply, e, f, cone]
    linarith only [lower,upper]

/-- Inject the at most `2^k` patterns into the available pairs of slots.
The functions and their assignments are chosen before any sweep rows. -/
private theorem assign {k : ℕ} (small : X.ncard ≤ k) (o : V) (hδ : 0 ≤ δ)
    (one : ∀ x ∈ X, L.oneMass x = r + u x) (flat : L.Flat X u δ) :
    ∃ e : Fin (2^k) → V → ℝ, (∀ i, Perturbation δ o (e i)) ∧
      ∀ a, ¬ Nested X u a → ∃ i, ∀ P : Law V, P.Sweep r (u + e i) →
        L.patternMass X a ≤ P.patternMass X a := by
  have card : Fintype.card (X → Bool) ≤ Fintype.card (Fin (2^k)) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact Nat.pow_le_pow_right (by decide) small
  obtain ⟨code⟩ := Function.Embedding.nonempty_of_card_le card
  choose f ok cover using fun b => cover_pattern o hδ one flat (fill X b)
  let e := Function.extend code f (fun _ => 0)
  have slot (b : X → Bool) : e (code b) = f b := code.injective.extend_apply _ _ _
  refine ⟨e,?_,?_⟩
  · intro i
    by_cases seen : ∃ b, code b = i
    · obtain ⟨b,rfl⟩ := seen
      rw [slot]
      exact ok b
    · have hz : e i = 0 := by simp [e, seen]
      rw [hz]
      exact ⟨rfl, fun x y => by simp; positivity⟩
  · intro a bad
    let b : X → Bool := fun x => a x
    have eq : Set.EqOn (fill X b) a X := fill_restrict X a
    refine ⟨code b, fun P hp => ?_⟩
    rw [slot] at hp
    rw [← L.patternMass_congr eq, ← P.patternMass_congr eq]
    exact cover b (fun hn => bad fun x hx y hy hxy => by
      rw [← eq hx, ← eq hy]
      exact hn x hx y hy hxy) P hp

end Geometry

/-- The unnormalized sum of the plus and minus sweeps in all slots. -/
def pairSum {m : ℕ} (P N : Fin m → Law V) : Law V :=
  Sampling.mixture (fun _ => 1) (fun _ => zero_le_one) (fun _ => id) fun i => (P i).plus (N i)

/-- Keep one copy of the random law and add mean sweeps so that the
result has as many slots as the paired list. -/
def padMean (L B : Law V) (k : ℕ) : Law V :=
  L.plus (B.scale (2 * (↑(2^k : ℕ) : ℝ) - 1) (by
    have h : (1 : ℝ) ≤ ↑(2^k : ℕ) := by exact_mod_cast (Nat.one_le_two_pow (n := k))
    linarith))

private lemma integral_plus (L M : Law V) (F : (V → Bool) → ℝ) :
    (L.plus M).integral F = L.integral F + M.integral F := by
  unfold integral plus
  erw [Fintype.sum_sum_type]
  rfl

lemma pairSum_integral {m : ℕ} (P N : Fin m → Law V) (F : (V → Bool) → ℝ) :
    (pairSum P N).integral F = ∑ i, ((P i).integral F + (N i).integral F) := by
  simp [pairSum, integral_mixture, integral_plus]

lemma padMean_integral (L B : Law V) (k : ℕ) (F : (V → Bool) → ℝ) :
    (L.padMean B k).integral F = L.integral F + (2 * (↑(2^k : ℕ) : ℝ) - 1) * B.integral F := by
  rw [padMean, integral_plus]
  simp [integral, scale, mul_assoc, mul_sum]
  rfl

private lemma total_test (L : Law V) : L.mass = L.integral (fun _ => 1) := by
  simp [mass,integral]

private lemma bit_test (L : Law V) (x : V) :
    L.oneMass x = L.integral (fun a => if a x then 1 else 0) := by
  simp [oneMass,integral,mul_ite]

private lemma pattern_test (L : Law V) (X : Set V) (a : V → Bool) :
    L.patternMass X a = L.integral (fun b => if Set.EqOn b a X then 1 else 0) := by
  simp [patternMass,integral,mul_ite]

/-- A mean sweep cannot give weight to an off-chain pattern. -/
private lemma Sweep.off_chain {B : Law V} (hb : B.Sweep r u) {a : V → Bool}
    (bad : ¬ Nested X u a) : B.patternMass X a = 0 := by
  apply sum_eq_zero
  intro i _
  split
  · rename_i same
    refine ((B.pos i).eq_or_lt.resolve_right fun hi => bad ?_).symm
    intro x hx y hy hxy
    rw [← same hx, ← same hy]
    exact hb.chain i hi x (Set.mem_univ _) y (Set.mem_univ _) hxy
  · rfl

/-- **Comparison on an adhesion**. For `m = 2^k`, the result compares
`L + (2m-1)[u]` with the sum of the `2m` new sweeps. Dividing by `2m`
is exactly `eq:compare`. Only the flatness bound, total mass and
one-masses of the average random sweep are required. -/
theorem compare_sweeps [Fintype V] [PseudoMetricSpace V] {k : ℕ}
    (small : X.ncard ≤ k) (o : V) (hδ : 0 ≤ δ)
    (mass : L.mass = r + r) (one : ∀ x ∈ X, L.oneMass x = r + u x)
    (flat : L.Flat X u δ) :
    ∃ e : Fin (2^k) → V → ℝ, (∀ i, Perturbation δ o (e i)) ∧
      ∀ (B : Law V) (P N : Fin (2^k) → Law V), B.Sweep r u →
      (∀ i, (P i).Sweep r (u + e i)) → (∀ i, (N i).Sweep r (u - e i)) →
      (L.padMean B k).Below (pairSum P N) X := by
  obtain ⟨e,he,cover⟩ := assign small o hδ one flat
  refine ⟨e, he, fun B P N hb hp hn => ?_⟩
  apply below_of_patterns u
  · -- The total mass is the same multiple of the common interval length.
    rw [total_test, total_test, padMean_integral, pairSum_integral]
    simp only [← total_test, mass, hb.mass, fun i => (hp i).mass, fun i => (hn i).mass,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  · -- The two signs cancel exactly at each vertex.
    intro x hx
    rw [bit_test, bit_test, padMean_integral, pairSum_integral]
    simp only [← bit_test, one x hx, hb.oneMass, fun i => (hp i).oneMass,
      fun i => (hn i).oneMass, Pi.add_apply, Pi.sub_apply]
    have cancel (i : Fin (2^k)) :
        r + (u x + e i x) + (r + (u x - e i x)) = 2 * (r + u x) := by ring
    simp only [cancel, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  · -- The assigned positive sweep pays the whole off-chain pattern.
    intro a bad
    obtain ⟨i,hi⟩ := cover a bad
    rw [pattern_test, pattern_test, padMean_integral, pairSum_integral]
    simp only [← pattern_test, hb.off_chain bad, mul_zero, add_zero]
    have nn (j : Fin (2^k)) (_ : j ∈ univ) :
        0 ≤ (P j).patternMass X a + (N j).patternMass X a :=
      add_nonneg (patternMass_nonneg ..) (patternMass_nonneg ..)
    exact (hi _ (hp i)).trans ((le_add_of_nonneg_right (patternMass_nonneg ..)).trans
      (single_le_sum nn (mem_univ i)))

/-- Construct the sweeps too, given room in the common cutoff for the
basepoint-normalized perturbations. This condition concerns the cutoff
alone. The perturbation functions in `compare_sweeps` did not require it. -/
theorem compare_exists [Fintype V] [PseudoMetricSpace V] {k : ℕ}
    (small : X.ncard ≤ k) (o : V) (hδ : 0 ≤ δ)
    (mass : L.mass = r + r) (one : ∀ x ∈ X, L.oneMass x = r + u x)
    (flat : L.Flat X u δ) (room : ∀ x, |u x| + 4 * δ * dist x o ≤ r) :
    ∃ (e : Fin (2^k) → V → ℝ) (B : Law V) (P N : Fin (2^k) → Law V),
      (∀ i, Perturbation δ o (e i)) ∧ B.Sweep r u ∧
      (∀ i, (P i).Sweep r (u + e i)) ∧ (∀ i, (N i).Sweep r (u - e i)) ∧
      (L.padMean B k).Below (pairSum P N) X := by
  obtain ⟨e,he,cover⟩ := compare_sweeps small o hδ mass one flat
  have bound (x : V) : |u x| ≤ r := (le_add_of_nonneg_right (by positivity)).trans (room x)
  have hr := (abs_nonneg _).trans (bound o)
  have both (i : Fin (2^k)) (x : V) : |u x| + |e i x| ≤ r := by
    have size := (he i).2 x o
    rw [(he i).1, sub_zero] at size
    exact (add_le_add le_rfl size).trans (room x)
  obtain ⟨B,hb⟩ := exists_sweep u hr (fun x => abs_le.mp (bound x))
  choose P hp using fun i => exists_sweep (u + e i) hr
    (fun x => abs_le.mp ((abs_add_le _ _).trans (both i x)))
  choose N hn using fun i => exists_sweep (u - e i) hr
    (fun x => abs_le.mp ((abs_sub _ _).trans (both i x)))
  exact ⟨e,B,P,N,he,hb,hp,hn,cover B P N hb hp hn⟩

#print axioms patternMass_nonneg
#print axioms pairSum_integral
#print axioms padMean_integral
#print axioms compare_sweeps
#print axioms compare_exists

end GNRS.Assembly.Law
