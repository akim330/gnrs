import Proofs.Combinatorics.GNRSColumnFresh

/-!
# Consistency of interpolated values and names

The choice of cone at a change depends on the entire predicate of
attaining cones. Agreement of these predicates preserves the name even
when several cones tie. This applies both to common prefixes of chains
and to different representatives of a point in the pseudometric space.
-/

noncomputable section
open scoped Classical
namespace GNRS.Column.Interpolation
variable {X : Type*} [PseudoMetricSpace X] {A : Data X}

/-- Equal sets of attaining cones give the same choice by proof irrelevance. -/
private lemma choose_same {P Q : Bool × Fin 3 → Prop}
    (hp : ∃ i, P i) (hq : ∃ i, Q i) (eq : ∀ i, P i ↔ Q i) :
    hp.choose = hq.choose := by
  have : P = Q := funext (fun i => propext (eq i))
  subst Q
  rfl

/-- At an unchanged value both chains inherit the previous name.
At a change they select from the same predicate of attaining cones. -/
private lemma names_eq {U W : ℕ → A.Node} {v w : X} {n : ℕ}
    (values : ∀ j ≤ n, value U j v = value W j w)
    (atoms : ∀ j ≤ n, ∀ i : Bool × Fin 3, atom U (j,i) v = atom W (j,i) w) :
    pick U n v = pick W n w := by
  induction n with
  | zero =>
    rw [pick, pick]
    apply congrArg (Prod.mk (0 : ℕ))
    apply choose_same
    intro i
    rw [values 0 le_rfl, atoms 0 le_rfl]
  | succ n ih =>
    rw [pick, pick]
    have same : value U (n+1) v = value U n v ↔ value W (n+1) w = value W n w := by
      rw [values _ le_rfl, values n (Nat.le_succ _)]
    by_cases h : value U (n+1) v = value U n v
    · rw [dite_eq_left h, dite_eq_left (same.mp h)]
      exact ih (fun j hj => values j (Nat.le.step hj)) (fun j hj => atoms j (Nat.le.step hj))
    · rw [dite_eq_right h, dite_eq_right (mt same.mpr h)]
      apply congrArg (Prod.mk (n+1))
      apply choose_same
      intro i
      rw [values _ le_rfl, atoms _ le_rfl]

/-- The prefix through depth n determines both the value and its selected name. -/
theorem prefix_eq {U W : ℕ → A.Node} {n : ℕ} (eq : ∀ j ≤ n, U j = W j) (v : X) :
    value U n v = value W n v ∧ pick U n v = pick W n v := by
  -- Equality as functions includes evaluations at the portals of later nodes.
  have vals (j : ℕ) (hj : j ≤ n) : value U j = value W j := by
    induction j with
    | zero => rw [value, value, eq _ hj]
    | succ j ih => rw [value, value, eq _ hj, ih (by omega)]
  refine ⟨congrFun (vals n le_rfl) v, names_eq (fun j hj => congrFun (vals j hj) v) ?_⟩
  intro j hj i
  unfold atom base
  dsimp only
  rw [eq j hj, vals (j-1) (by omega)]

/-- Both values and names agree on points at distance zero, since every
value function and every candidate cone is 1-Lipschitz. -/
theorem zero_eq (U : ℕ → A.Node) (n : ℕ) {v w : X} (zero : dist v w = 0) :
    value U n v = value U n w ∧ pick U n v = pick U n w := by
  have equal (f : X → ℝ) (h : Short f) : f v = f w :=
    sub_eq_zero.mp (abs_nonpos_iff.mp ((h v w).trans_eq zero))
  have vals (j : ℕ) := equal _ (short U j)
  exact ⟨vals n, names_eq (fun j _ => vals j) (fun j _ i => equal _ (atom_short U (j,i)))⟩

#print axioms prefix_eq
#print axioms zero_eq

end GNRS.Column.Interpolation
