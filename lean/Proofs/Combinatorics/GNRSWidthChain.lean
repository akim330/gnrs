import Proofs.Combinatorics.GNRSWidthLift

/-!
# Nested columns and their oriented traces

A set of columns can be represented on one ordered sweep exactly
when the supports of its columns are totally ordered by inclusion
on positive rows. Recording this property intrinsically lets us
glue finite laws without introducing a continuous threshold space.
-/

noncomputable section
open scoped Classical
namespace GNRS.Width
open Assembly Finset

variable {V : Type*} {I : Type} {X Y : Set V} {s : Finset I}
  {A B C : I → Law V} {L M N : Law V} {x y : V} {i : I}

/-- The threshold columns of a slot. Their order is not prescribed
in advance and may acquire ties at a refresh. -/
def Chain (L : Law V) (X : Set V) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, Rising L x y ∨ Rising L y x

theorem one_bounds (L : Law V) (v : V) : 0 ≤ L.oneMass v ∧ L.oneMass v ≤ L.mass := by
  constructor
  · exact sum_nonneg fun i _ => by split; exact L.pos i; exact le_rfl
  · apply sum_le_sum
    intro i _
    split
    · exact le_rfl
    · exact L.pos i

theorem Rising.cost (rise : Rising L x y) :
    L.cost x y = L.oneMass y - L.oneMass x := by
  unfold Law.cost Law.oneMass
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  rcases (L.pos j).eq_or_lt with zero | pos
  · simp [← zero]
  have h := rise j pos
  cases e : L.bit j x <;> cases f : L.bit j y <;> simp [e, f] at h ⊢

theorem Rising.mono (rise : Rising L x y) : L.oneMass x ≤ L.oneMass y := by
  rw [← sub_nonneg, ← rise.cost]
  exact (abs_nonneg _).trans (L.gap_le_cost x y)

theorem Chain.mono (chain : Chain L X) (sub : Y ⊆ X) : Chain L Y :=
  fun _ hx _ hy => chain _ (sub hx) _ (sub hy)

theorem Chain.transfer (chain : Chain L X) (h : M.AgreeOn L Y) (sub : X ⊆ Y) :
    Chain M X := by
  intro x hx y hy
  exact (chain x hx y hy).imp
    (fun rise => rise.transfer h.below (sub hx) (sub hy))
    (fun rise => rise.transfer h.below (sub hy) (sub hx))

theorem Chain.ordered (chain : Chain L X) (hx : x ∈ X) (hy : y ∈ X)
    (ord : L.oneMass x ≤ L.oneMass y) : Rising L x y := by
  rcases chain x hx y hy with rise | rev
  · exact rise
  · apply L.saturated
    rw [L.symm, rev.cost]
    linarith only [ord]

theorem sweep_chain {u : V → ℝ} {r : ℝ} (sweep : L.Sweep r u) (X : Set V) : Chain L X := by
  intro x _ y _
  rcases le_total (u x) (u y) with lo | hi
  · exact .inl fun j hj => sweep.chain j hj x (Set.mem_univ _) y (Set.mem_univ _) lo
  · exact .inr fun j hj => sweep.chain j hj y (Set.mem_univ _) x (Set.mem_univ _) hi

/-- Clear the least column in order to recover arbitrary oriented
test integrals from column masses alone. -/
private def clear (x : V) (b : V → Bool) (y : V) : Bool := if y = x then false else b y

private theorem peel {F : (V → Bool) → ℝ} (hf : Law.Reads X F)
    (rise : ∀ y ∈ X, Rising L x y) :
    L.integral F = L.integral (F ∘ clear x) +
      L.oneMass x * (F (fun _ => true) - F (clear x (fun _ => true))) := by
  unfold Law.integral Law.oneMass
  rw [sum_mul, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rcases (L.pos j).eq_or_lt with e | pos
  · simp [← e]
  cases bit : L.bit j x
  · have same : clear x (L.bit j) = L.bit j := by
      funext y
      by_cases hy : y = x <;> simp [clear, hy, bit]
    simp [same]
  · have all : Set.EqOn (L.bit j) (fun _ => true) X :=
      fun y hy => rise y hy j pos bit
    have old : Set.EqOn (clear x (L.bit j)) (clear x (fun _ => true)) X := by
      intro y hy
      simp only [clear, all hy]
    rw [Function.comp_apply, hf _ _ old, hf _ _ all, ite_eq_left rfl]
    ring

/-- Two chains with the same column masses and common total mass
have identical oriented traces. -/
theorem Chain.agree [Fintype V] (hL : Chain L X) (hM : Chain M X)
    (mass : L.mass = M.mass) (same : ∀ x ∈ X, L.oneMass x = M.oneMass x) :
    L.AgreeOn M X := by
  suffices aux : ∀ t : Finset V, (↑t : Set V) ⊆ X → L.AgreeOn M t by
    simpa using aux X.toFinset (by simp)
  intro t
  induction t using Finset.strongInductionOn with
  | _ t ih =>
    intro sub F hf
    rcases t.eq_empty_or_nonempty with e | nonempty
    · subst t
      have constant (a : V → Bool) : F a = F (fun _ => false) := hf _ _ (by simp)
      unfold Law.mass at mass
      simp only [Law.integral, constant, ← sum_mul, mass]
    obtain ⟨x, hx, least⟩ := t.exists_min_image L.oneMass nonempty
    have riseL (y) (hy : y ∈ t) : Rising L x y :=
      hL.ordered (sub hx) (sub hy) (least y hy)
    have riseM (y) (hy : y ∈ t) : Rising M x y := by
      apply hM.ordered (sub hx) (sub hy)
      rw [← same x (sub hx), ← same y (sub hy)]
      exact least y hy
    have read : Law.Reads (t.erase x) (F ∘ clear x) := by
      intro a b e
      apply hf
      intro y hy
      by_cases neq : y = x
      · simp [clear, neq]
      · simp only [clear, e (show y ∈ t.erase x from mem_erase.mpr ⟨neq, hy⟩)]
    have rest := ih _ (erase_ssubset hx)
      (fun _ hy => sub (mem_of_mem_erase hy)) _ read
    rw [peel hf riseL, peel hf riseM, rest, same x (sub hx)]

#print axioms one_bounds
#print axioms Rising.cost
#print axioms Rising.mono
#print axioms Chain.mono
#print axioms Chain.transfer
#print axioms Chain.ordered
#print axioms sweep_chain
#print axioms peel
#print axioms Chain.agree

end GNRS.Width
