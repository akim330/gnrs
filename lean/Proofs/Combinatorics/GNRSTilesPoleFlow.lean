import Proofs.Combinatorics.GNRSTilesPoleOrder

/-!
# Returning an imbalance through the pole

A partial flow may fail to balance on the boundary. One new pole
can absorb exactly these imbalances through its spokes. Its own
balance follows by summing both directions of every old edge.
-/

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph Disc Column Column.Spin Depth

universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {L M : List V}
  {x y z a b : V} {S T : Set V} {c d : V → V → ℤ}

namespace Pole

/-- A single pole attached to every listed vertex. -/
def cone (G : SimpleGraph V) (L : List V) : SimpleGraph (Option V) where
  Adj
    | some x, some y => G.Adj x y
    | none, some x | some x, none => x ∈ L
    | none, none => False
  symm := by
    constructor
    rintro (_|x) (_|y) h
    · exact h
    · exact h
    · exact h
    exact (show G.Adj x y from h).symm
  loopless := by
    constructor
    rintro (_|x) h
    · exact h
    exact (show G.Adj x x from h).ne rfl

omit [Fintype V] in
/-- The pole is drawn by keeping just the first of the two old caps. -/
theorem planar (B : Ring G S L M) : Trace.TwoExcluded (cone G L) := by
  let f : Option V → V ⊕ Fin 2
    | some x => .inl x
    | none => .inr 0
  have inj : Function.Injective f := by
    rintro (_|x) (_|y) eq <;> simp [f] at *
    exact eq
  have adj : ∀ x y, (cone G L).Adj x y → (capped G (rims L M)).Adj (f x) (f y) := by
    rintro (_|x) (_|y) h
    · exact h
    · change y ∈ rims L M 0
      simpa [rims] using (show y ∈ L from h)
    · change x ∈ rims L M 0
      simpa [rims] using (show x ∈ L from h)
    exact h
  exact ⟨fun m => B.planar.1 (m.injective_map f inj adj),
    fun m => B.planar.2 (m.injective_map f inj adj)⟩

/-- Conservation away from the listed vertices is sufficient. -/
structure Partial (G : SimpleGraph V) (L : List V) (c : V → V → ℤ) : Prop where
  anti : ∀ x y, c x y = -c y x
  support : ∀ x y, ¬G.Adj x y → c x y = 0
  balance : ∀ x, x ∉ L → ∑ y, c x y = 0

/-- Use the pole to balance every ordinary row. -/
def lift (c : V → V → ℤ) : Option V → Option V → ℤ
  | some x, some y => c x y
  | some x, none => -(∑ y, c x y)
  | none, some x => ∑ y, c x y
  | none, none => 0

theorem Partial.total (h : Partial G L c) : ∑ x, ∑ y, c x y = 0 := by
  have e : (∑ x, ∑ y, c x y) = -(∑ x, ∑ y, c x y) := by
    conv => rhs; rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => h.anti _ _
  omega

theorem Partial.route (h : Partial G L c) : Circulation (cone G L) (lift c) := by
  constructor
  · rintro (_|x) (_|y) <;> simp [lift]
    exact h.anti _ _
  · rintro (_|x) (_|y) m
    · rfl
    · exact h.balance _ m
    · exact neg_eq_zero.mpr (h.balance _ m)
    exact h.support _ _ m
  rintro (_|x)
  · simp only [Fintype.sum_option,lift,h.total,add_zero]
  simp [Fintype.sum_option,lift]

#print axioms cone
#print axioms planar
#print axioms Partial
#print axioms lift
#print axioms Partial.total
#print axioms Partial.route

end Pole
end GNRS.Tiles
