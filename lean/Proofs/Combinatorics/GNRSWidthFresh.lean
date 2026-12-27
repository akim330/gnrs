import Proofs.Combinatorics.GNRSWidthConservation

/-!
# Refresh one slot while holding all others fixed

The finite trial kernel reads only the designated slot and writes
only to it. The mean identity conditioned on all other slots thus
survives every refresh, including one in the frozen slot itself.
Repeated one-slot operations give the independently sampled slots
of a station.
-/

noncomputable section
open scoped Classical
namespace GNRS.Width
open Assembly Finset

variable {V : Type*} {I : Type} {i j : I} {s : Finset I} {X Y : Set V}
  {P : Trial (I → Law V)} {A B C : I → Law V} {m g : ℝ} {x y : V}

theorem Trial.mul_right {α : Type*} (T : Trial α) (f : α → ℝ) (c : ℝ) :
    T.E (fun x => f x * c) = T.E f * c := by
  simp only [Trial.E, sum_mul, mul_assoc]

/-- Replace a single value in an assignment. -/
def put (B : I → Law V) (i : I) (L : Law V) := Function.update B i L

@[simp] theorem put_here (B : I → Law V) (i : I) (L : Law V) : put B i L i = L :=
  Function.update_self _ _ _

theorem put_else (h : j ≠ i) (B : I → Law V) (L : Law V) : put B i L j = B j :=
  Function.update_of_ne h _ _

/-- Draw on one slot after the descendant assignment is known. -/
def fresh (X : Set V) (i : I) (B : I → Law V) : Trial (I → Law V) :=
  (Bucket.resample (B i) X).map (put B i)

theorem Ignores.put {α : Type*} {F : (I → Law V) → α} (free : Ignores i F)
    (B : I → Law V) (L : Law V) : F (Width.put B i L) = F B :=
  free _ _ fun _ ne => put_else ne _ _

theorem Ignores.fresh {F : (I → Law V) → ℝ} (free : Ignores i F)
    (X : Set V) (B : I → Law V) : (Width.fresh X i B).E F = F B := by
  rw [Width.fresh, Trial.map_E]
  exact Trial.eq _ fun _ => free.put _ _

theorem fresh_preserves (X : Set V) (i j : I) :
    PreservesSlot (V := V) (fresh X j) i := by
  constructor
  · intro F free B C same
    change (fresh X j B).E F = (fresh X j C).E F
    by_cases e : j = i
    · subst j
      rw [free.fresh, free.fresh]
      exact free B C same
    rw [fresh, fresh, Trial.map_E, Trial.map_E, same j e]
    apply Trial.congr
    intro r
    apply free
    intro k hk
    by_cases h : k = j
    · subst k
      rw [put_here, put_here]
    · rw [put_else h, put_else h, same k hk]
  · intro F free B x m
    by_cases e : i = j
    · subst j
      rw [free.fresh, fresh, Trial.map_E]
      simp only [free.put, put_here]
      rw [Trial.smul, Trial.minus, Trial.const, Bucket.expected_one]
    · rw [fresh, Trial.map_E, Trial.map_E]
      simp only [put_else e]
      rw [Trial.mul_right]

/-- At every realization, all the other slots are untouched and the
new law in the distinguished slot is an actual copied law. -/
theorem fresh_all {p : (I → Law V) → Prop}
    (h : ∀ z, Bucket.Good (B i) X z → p (put B i (Bucket.copy (B i) X z))) :
    (fresh X i B).All p :=
  Bucket.resample_all (B i) X (p := fun L => p (put B i L)) h

theorem fresh_one (X : Set V) (i : I) (B : I → Law V) (j : I) (x : V) :
    (fresh X i B).E (fun C => (C j).oneMass x) = (B j).oneMass x := by
  rw [fresh, Trial.map_E]
  by_cases e : j = i
  · subst j
    simp only [put_here, Bucket.expected_one]
  · simp only [put_else e, Trial.const]

/-- A station trace holds exactly, for each slot and each realization. -/
theorem fresh_trace (X : Set V) (i : I) (B : I → Law V) :
    (fresh X i B).All fun C => ∀ j, (C j).AgreeOn (B j) X := by
  apply fresh_all
  intro z hz j
  by_cases e : j = i
  · subst j
    rw [put_here]
    exact hz.trace
  · rw [put_else e]
    exact Law.AgreeOn.refl _ _

theorem fresh_rising (X : Set V) (i : I) (h : Rising (B j) x y) :
    (fresh X i B).All fun C => Rising (C j) x y := by
  apply fresh_all
  intro z hz
  by_cases e : j = i
  · subst j
    rw [put_here]
    exact hz.rising h
  · rw [put_else e]
    exact h

theorem fresh_chain (X : Set V) (i : I) (h : Chain (B j) Y) :
    (fresh X i B).All fun C => Chain (C j) Y := by
  apply fresh_all
  intro z hz
  by_cases e : j = i
  · subst j
    rw [put_here]
    exact hz.chain h
  · rw [put_else e]
    exact h

theorem fresh_conserves [Fintype I] (P : Trial (I → Law V)) (X : Set V) (i : I) :
    Conserves P (fresh X i) := by
  intro j x
  unfold total
  rw [Trial.sum (fresh X i (P.val j)) univ (fun k C => (C k).oneMass x)]
  exact sum_congr rfl fun k _ => fresh_one X i (P.val j) k x

#print axioms Trial.mul_right
#print axioms put_here
#print axioms put_else
#print axioms Ignores.put
#print axioms Ignores.fresh
#print axioms fresh_preserves
#print axioms fresh_all
#print axioms fresh_one
#print axioms fresh_trace
#print axioms fresh_rising
#print axioms fresh_chain
#print axioms fresh_conserves

end GNRS.Width
