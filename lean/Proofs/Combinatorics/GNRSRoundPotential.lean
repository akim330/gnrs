import Proofs.Combinatorics.GNRSCylinderApex

/-!
# An integer potential from the vanishing intersection form

For a fixed circulation compare each incidence against the
circulation using its local order. One may add a constant at a
vertex to all these comparisons. The resulting differences along
edges integrate to an integer potential. Indeed two unit flows
between the same vertices differ by a circulation. No embedding
theorem for continuous curves is used.
-/

noncomputable section
open scoped Classical
namespace GNRS.Round
open SimpleGraph Disc Column Spin Set

variable {V : Type*} [Fintype V] {G H : SimpleGraph V}
  {x y z a b c d u v : V} {L M P Q : List V} {A B S T : Set V}

/-- Unit flow from a to b, allowing arbitrary signed multiplicities. -/
structure UnitFlow (G : SimpleGraph V) (a b : V) (f : V → V → ℤ) : Prop where
  reverse : ∀ x y, f x y = -f y x
  support : ∀ x y, ¬G.Adj x y → f x y = 0
  divergence : ∀ x, ∑ y, f x y = pulse a x - pulse b x

variable {f g M₀ : V → V → ℤ}

lemma UnitFlow.zero (G : SimpleGraph V) (a : V) : UnitFlow G a a (fun _ _ => 0) :=
  ⟨by simp,by simp,by simp⟩

lemma UnitFlow.step (w : UnitFlow G a b f) (e : G.Adj b c) :
    UnitFlow G a c (fun i j => f i j + arc b c i j) := by
  refine ⟨?_,?_,?_⟩
  · intro i j
    rw [w.reverse,arc_anti,neg_add]
  · intro i j off
    rw [w.support _ _ off,arc_zero e off,add_zero]
  intro i
  rw [Finset.sum_add_distrib,w.divergence,arc_sum]
  ring

lemma UnitFlow.between (h : G.Reachable a b) : ∃ f, UnitFlow G a b f := by
  rw [reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact ⟨_,zero _ _⟩
  | tail _ e ih => exact ⟨_,ih.choose_spec.step e⟩

lemma UnitFlow.difference (w : UnitFlow G a b f) (r : UnitFlow G a b g) :
    Circulation G (fun x y => f x y - g x y) := by
  refine ⟨?_,?_,?_⟩
  · intro i j
    rw [w.reverse,r.reverse]
    ring
  · intro i j off
    rw [w.support _ _ off,r.support _ _ off,sub_self]
  intro i
  rw [Finset.sum_sub_distrib,w.divergence,r.divergence,sub_self]

/-- Pairing with an arbitrary integer array. -/
def cost (D : Rotation G) (M₀ f : V → V → ℤ) : ℤ :=
  ∑ i, pair (D.rank i) (M₀ i) (f i)

lemma independent (D : Rotation G) (c : Circulation G M₀)
    (s : UnitFlow G a b f) (t : UnitFlow G a b g) : cost D M₀ f = cost D M₀ g := by
  have e := D.flat _ _ c (s.difference t)
  simp only [Spin.sub_right,Finset.sum_sub_distrib,sub_eq_zero] at e
  exact e

lemma single (D : Rotation G) (M₀ : V → V → ℤ) (x y : V) :
    cost D M₀ (fun i j => pulse x i * pulse y j) =
      pair (D.rank x) (M₀ x) (pulse y) := by
  unfold cost
  rw [Finset.sum_eq_single x]
  · simp [pulse]; rfl
  · intro i _ ne
    simp [pair,pulse,ne]
  simp

lemma cost_step (D : Rotation G) (M₀ f : V → V → ℤ) (x y : V) :
    cost D M₀ (fun i j => f i j + arc x y i j) =
      cost D M₀ f +
        (pair (D.rank x) (M₀ x) (pulse y) - pair (D.rank y) (M₀ y) (pulse x)) := by
  rw [← single D M₀ x y,← single D M₀ y x]
  simp only [cost,pair,arc,mul_add,mul_sub,add_mul,sub_mul,
    Finset.sum_add_distrib,Finset.sum_sub_distrib]

/-- The endpoint difference absorbs any constant on a whole row. -/
theorem primitive (D : Rotation G) (c : Circulation G M₀) (h : V → ℤ) :
    ∃ w : V → ℤ, ∀ ⦃x y⦄, G.Adj x y →
      w y + (h y + pair (D.rank y) (M₀ y) (pulse x)) =
        w x + (h x + pair (D.rank x) (M₀ x) (pulse y)) := by
  choose base rep using fun C : G.ConnectedComponent => C.exists_rep
  have reach (x) : G.Reachable (base (G.connectedComponentMk x)) x :=
    ConnectedComponent.exact (rep _)
  choose flow ok using fun x => UnitFlow.between (reach x)
  refine ⟨fun x => cost D M₀ (flow x) - h x,?_⟩
  intro x y e
  have s := (ok x).step e
  rw [ConnectedComponent.connectedComponentMk_eq_of_adj e] at s
  dsimp only
  rw [independent D c (ok y) s,cost_step]
  omega


#print axioms UnitFlow
#print axioms UnitFlow.zero
#print axioms UnitFlow.step
#print axioms UnitFlow.between
#print axioms UnitFlow.difference
#print axioms cost
#print axioms independent
#print axioms single
#print axioms cost_step
#print axioms primitive

end GNRS.Round
