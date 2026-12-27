import Proofs.Combinatorics.GNRSAssemblyCoreSweep
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.Perm

/-!
# Selecting free slots and averaging their traces

At a station with at most `k` vertices, associate a sorting permutation to
each scalar. One such permutation per sign gives at most `(k!)²` choices.
For the core law one scalar per index gives at most `k!` choices. A common
permutation rules out every strict inversion.

The selected sweeps then have the same summed trace on the station as
copies of the mean sweep. We prove the identity on arbitrary tests of
the station bits, retaining both constant rows and allowing ties.
-/

noncomputable section
namespace GNRS.Assembly.Law

open Finset
open scoped Classical

variable {V I J : Type*} [Fintype V] {X : Set V}

/-- Select exactly `n` free indices without an inversion at any of the
`J` signs. The count is uniform in the total number of vertices. -/
theorem select_slots [Fintype J] {k n : ℕ} (small : X.ncard ≤ k)
    (free : Finset I) (many : (Nat.factorial k) ^ Fintype.card J * (n-1) < free.card)
    (f : I → J → V → ℝ) :
    ∃ s ⊆ free, s.card = n ∧ ∀ i ∈ s, ∀ j ∈ s, ∀ t : J, ∀ x ∈ X, ∀ y ∈ X,
      f i t x < f i t y → f j t x ≤ f j t y := by
  let e := (Fintype.equivFin X).symm
  let values (i : I) (t : J) (a : Fin (Fintype.card X)) := f i t (e a)
  let code (i : I) (t : J) := Tuple.sort (values i t)
  let T := univ (α := J → Equiv.Perm (Fin (Fintype.card X)))
  have count : T.card ≤ (Nat.factorial k) ^ Fintype.card J := by
    unfold T
    rw [card_univ, Fintype.card_fun, Fintype.card_perm,
      Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact Nat.pow_le_pow_left (Nat.factorial_le small) _
  obtain ⟨p,_,lots⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := free) (t := T) (f := code) (fun _ _ => mem_univ _)
    ((Nat.mul_le_mul_right (n-1) count).trans_lt many)
  have atLeast : n ≤ (free.filter (fun i => code i = p)).card := by omega
  obtain ⟨s,sub,size⟩ := exists_subset_card_eq atLeast
  refine ⟨s,sub.trans (filter_subset _ _),size,?_⟩
  intro i hi j hj t x hx y hy hxy
  have sorted (l : I) (hl : l ∈ s) : Monotone (values l t ∘ p t) := by
    rw [← (mem_filter.mp (sub hl)).2]
    exact Tuple.monotone_sort _
  let index (x : X) := (p t).symm (e.symm x)
  have atIndex (l : I) (x : X) : (values l t ∘ p t) (index x) = f l t x := by
    simp [values,index]
  have ord : index ⟨x,hx⟩ ≤ index ⟨y,hy⟩ := by
    by_contra! h
    have rev := sorted i hi h.le
    rw [atIndex, atIndex] at rev
    exact hxy.not_ge rev
  have weak := sorted j hj ord
  rw [atIndex, atIndex] at weak
  exact weak

omit [Fintype V] in
/-- A strict decrease at one index forces a weak decrease at all
selected indices, and hence a strict decrease in their sum. -/
lemma common_order (s : Finset I) (f : I → V → ℝ) (u : V → ℝ)
    (agree : ∀ i ∈ s, ∀ j ∈ s, ∀ x ∈ X, ∀ y ∈ X, f i x < f i y → f j x ≤ f j y)
    (mean : ∀ x ∈ X, (∑ i ∈ s, f i x) = s.card * u x) :
    ∀ i ∈ s, ∀ x ∈ X, ∀ y ∈ X, u x ≤ u y → f i x ≤ f i y := by
  intro i hi x hx y hy hxy
  by_contra! rev
  have lt : (∑ j ∈ s, f j y) < ∑ j ∈ s, f j x :=
    sum_lt_sum (fun j hj => agree i hi j hj y hy x hx rev) ⟨i,hi,rev⟩
  rw [mean x hx, mean y hy] at lt
  exact lt.not_ge (mul_le_mul_of_nonneg_left hxy (Nat.cast_nonneg _))

/-- Clear one bit, leaving all other coordinates intact. -/
private def clearAt (x : V) (a : V → Bool) (y : V) := if y = x then false else a y

omit [Fintype V] in
/-- On nested rows, a one at a minimum forces the entire station to
equal one. The effect of clearing that bit is therefore linear in its
one-mass, for *any* test of the station. -/
private lemma remove_min {F : (V → Bool) → ℝ} (read : Reads X F)
    {x : V} {L : Law V} {r : ℝ} {u : V → ℝ} (hs : L.Sweep r u)
    (least : ∀ y ∈ X, u x ≤ u y) :
    L.integral F = L.integral (F ∘ clearAt x) +
      (r + u x) * (F (fun _ => true) - F (clearAt x (fun _ => true))) := by
  rw [← hs.oneMass]
  unfold integral oneMass
  rw [sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rcases (L.pos i).eq_or_lt with hw | hw
  · simp [← hw]
  cases eq : L.bit i x
  · have same : clearAt x (L.bit i) = L.bit i := by
      funext y
      by_cases h : y = x <;> simp [clearAt,h,eq]
    simp [same]
  · have same : Set.EqOn (L.bit i) (fun _ => true) X :=
      fun y hy => hs.chain i hw x (Set.mem_univ _) y (Set.mem_univ _) (least y hy) eq
    have old : Set.EqOn (clearAt x (L.bit i)) (clearAt x (fun _ => true)) X := by
      intro y hy
      simp only [clearAt, same hy]
    rw [Function.comp_apply, read _ _ old, read _ _ same, ite_eq_left rfl]
    ring

/-- Averaging a compatible group of slots preserves every oriented
trace test, for any number of chosen slots. The output scalar `u` need
agree with the arithmetic mean only on the station. -/
theorem average_trace {r : ℝ} (s : Finset I) (f : I → V → ℝ) (u : V → ℝ)
    (agree : ∀ i ∈ s, ∀ j ∈ s, ∀ x ∈ X, ∀ y ∈ X, f i x < f i y → f j x ≤ f j y)
    (mean : ∀ x ∈ X, (∑ i ∈ s, f i x) = s.card * u x)
    (L : I → Law V) (B : Law V) (hs : ∀ i ∈ s, (L i).Sweep r (f i))
    (hb : B.Sweep r u) (F : (V → Bool) → ℝ) (read : Reads X F) :
    (∑ i ∈ s, (L i).integral F) = s.card * B.integral F := by
  have ordered := common_order s f u agree mean
  clear agree
  -- Convert to a finite set for induction without changing the test.
  suffices aux : ∀ t : Finset V, (↑t : Set V) ⊆ X → ∀ H, Reads t H →
      (∑ i ∈ s, (L i).integral H) = s.card * B.integral H by
    exact aux X.toFinset (by simp) F (by simpa using read)
  intro t
  induction t using Finset.strongInductionOn with
  | _ t ih =>
    intro sub H rh
    rcases t.eq_empty_or_nonempty with he | he
    · subst t
      have val (N : Law V) : N.integral H = N.mass * H (fun _ => false) := by
        have same (a : V → Bool) : H a = H (fun _ => false) := rh _ _ (by simp)
        simp only [integral, same, ← sum_mul, mass]
      rw [val B, hb.mass]
      calc
        _ = ∑ _ ∈ s, (r + r) * H (fun _ => false) := by
          exact sum_congr rfl fun i hi => by rw [val (L i), (hs i hi).mass]
        _ = _ := by rw [sum_const, nsmul_eq_mul]
    obtain ⟨x,hx,least⟩ := t.exists_min_image u he
    have rest : Reads (t.erase x) (H ∘ clearAt x) := by
      intro a b e
      apply rh
      intro y hy
      by_cases h : y = x
      · simp [clearAt,h]
      · simp only [clearAt,e (show y ∈ t.erase x from mem_erase.mpr ⟨h,hy⟩)]
    have small := ih _ (erase_ssubset hx)
      (fun _ hy => sub (mem_of_mem_erase hy)) _ rest
    let c := H (fun _ => true) - H (clearAt x (fun _ => true))
    rw [remove_min rh (x := x) hb least]
    calc
      _ = ∑ i ∈ s, ((L i).integral (H ∘ clearAt x) + (r + f i x) * c) := by
        refine sum_congr rfl fun i hi => remove_min rh (x := x) (hs i hi) ?_
        intro y hy
        exact ordered i hi x (sub hx) y (sub hy) (least y hy)
      _ = _ := by
        rw [sum_add_distrib, small, ← sum_mul, sum_add_distrib, mean x (sub hx),
          sum_const, nsmul_eq_mul]
        unfold c
        ring

#print axioms select_slots
#print axioms common_order
#print axioms average_trace

end GNRS.Assembly.Law
