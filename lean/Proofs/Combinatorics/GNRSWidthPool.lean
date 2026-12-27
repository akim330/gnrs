import Proofs.Combinatorics.GNRSAssemblyCoreCompare

/-!
# Pooling scalar slots

The transition of §9.5 uses the unnormalized sum on just the
selected slots. Pooling remembers the slot tag in the sample
space. Thus an implication on all positive pooled rows can also
be used independently on each selected slot.
-/

noncomputable section
open scoped Classical
namespace GNRS.Width
open Assembly Finset

variable {V : Type*} {I : Type} {X Y : Set V} {s : Finset I}
  {A B C : I → Law V} {L M N : Law V} {x y : V} {i : I}

/-- Sum the measures on a selected sublist, with their tags retained. -/
def pool (s : Finset I) (A : I → Law V) : Law V :=
  Sampling.mixture (fun _ : s => 1) (fun _ => zero_le_one) (fun _ => id)
    (fun i => A i.val)

theorem pool_congr (agree : ∀ i ∈ s, A i = B i) : pool s A = pool s B := by
  have eq : (fun i : s => A i.val) = (fun i : s => B i.val) :=
    funext fun i => agree _ i.property
  unfold pool
  rw [eq]

theorem pool_integral (s : Finset I) (A : I → Law V) (F : (V → Bool) → ℝ) :
    (pool s A).integral F = ∑ i ∈ s, (A i).integral F := by
  rw [pool, Law.integral_mixture]
  simp only [one_mul]
  exact sum_coe_sort s (fun i => (A i).integral F)

theorem pool_cost (s : Finset I) (A : I → Law V) (x y : V) :
    (pool s A).cost x y = ∑ i ∈ s, (A i).cost x y := by
  rw [pool, Sampling.cost_mixture]
  simp only [one_mul, id_eq]
  exact sum_coe_sort s (fun i => (A i).cost x y)

theorem pool_oneMass (s : Finset I) (A : I → Law V) (x : V) :
    (pool s A).oneMass x = ∑ i ∈ s, (A i).oneMass x := by
  simpa [Law.oneMass, Law.integral, mul_ite] using
    pool_integral s A (fun a => if a x then 1 else 0)

theorem pool_mass (s : Finset I) (A : I → Law V) :
    (pool s A).mass = ∑ i ∈ s, (A i).mass := by
  simpa [Law.mass, Law.integral] using pool_integral s A (fun _ => 1)

theorem pool_pattern (s : Finset I) (A : I → Law V) (X : Set V) (b : V → Bool) :
    (pool s A).patternMass X b = ∑ i ∈ s, (A i).patternMass X b := by
  simpa [Law.patternMass, Law.integral, mul_ite] using
    pool_integral s A (fun a => if Set.EqOn a b X then 1 else 0)

theorem pool_agree (agree : ∀ i ∈ s, (A i).AgreeOn (B i) X) :
    (pool s A).AgreeOn (pool s B) X := by
  intro F hf
  rw [pool_integral, pool_integral]
  exact sum_congr rfl fun i hi => agree i hi F hf

/-- A single directed implication on the positive rows of a law. -/
def Rising (L : Law V) (x y : V) : Prop :=
  ∀ j, 0 < L.w j → L.bit j x = true → L.bit j y = true

theorem Rising.transfer (rise : Rising M x y) (h : L.Below M X) (hx : x ∈ X) (hy : y ∈ X) :
    Rising L x y := h.implication hx hy rise

theorem pool_rising : Rising (pool s A) x y ↔ ∀ i ∈ s, Rising (A i) x y := by
  constructor
  · intro poolrise i hi j pos
    exact poolrise ⟨⟨i, hi⟩, j⟩ (by simpa [pool, Sampling.mixture] using pos)
  · rintro rise ⟨i, j⟩ pos
    exact rise i.val i.property j (by simpa [pool, Sampling.mixture] using pos)

#print axioms pool_congr
#print axioms pool_integral
#print axioms pool_cost
#print axioms pool_oneMass
#print axioms pool_mass
#print axioms pool_pattern
#print axioms pool_agree
#print axioms Rising.transfer
#print axioms pool_rising

end GNRS.Width
