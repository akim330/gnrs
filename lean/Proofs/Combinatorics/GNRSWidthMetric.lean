import Proofs.Combinatorics.GNRSWidthTable

/-!
# The pendant metric on the display

Each marker is a new leaf at distance `M R` from the chosen center
of its cell. Replacing two distinct points by arbitrary incident
vertices never increases their distance. Replacing them by the same
incident vertex when the points coincide handles the diagonal as well.
-/

noncomputable section
open scoped Classical
namespace GNRS.Width.Display
open SimpleGraph Problem Assembly Finset

universe u

variable {V : Type u} {G : SimpleGraph V} {n k : ℕ} {l : V → V → ℝ}
  {T : Decomposition G n} {a : ℝ} {h : V → ℝ} (P : Display T l h k a)

  {p q : P.X} {x y : V}

/-- The marker stem at a true vertex has length zero. -/
def stem (p : P.X) : ℝ := coverBound k * P.R p

/-- Extended graph distance with one pendant edge per marker. -/
def D (p q : P.X) : ℝ :=
  if p = q then 0 else distance G l (P.foot p) (P.foot q) + P.stem p + P.stem q

theorem stem_nonneg (p : P.X) : 0 ≤ P.stem p :=
  mul_nonneg (Nat.cast_nonneg _) (P.R_nonneg _)

theorem stem_pos (m : P.Mark) : 0 < P.stem (.inr m) := by
  have : (0 : ℝ) < coverBound k := lt_of_lt_of_le zero_lt_one (cover_pos k)
  unfold stem R
  positivity

theorem D_self (p : P.X) : P.D p p = 0 := by simp [D]

variable [Fintype V]

theorem D_comm (p q : P.X) : P.D p q = P.D q p := by
  by_cases e : p = q
  · rw [e]
  · rw [D, D, ite_eq_right e, ite_eq_right (Ne.symm e), P.hl.dist_symm P.gc]
    ring

theorem D_true (x y : V) : P.D (.inl x) (.inl y) = distance G l x y := by
  by_cases e : x = y
  · rw [e, P.D_self, P.hl.dist_zero P.gc]
  · simp [D, e, foot, R, stem]

theorem D_nonneg (p q : P.X) : 0 ≤ P.D p q := by
  unfold D
  split
  · exact le_rfl
  · exact add_nonneg (add_nonneg (P.hl.dist_nonneg P.gc _ _) (P.stem_nonneg _))
      (P.stem_nonneg _)

theorem D_pos (ne : p ≠ q) : 0 < P.D p q := by
  cases p with
  | inl x =>
    cases q with
    | inl y =>
      rw [P.D_true]
      exact P.hl.dist_pos P.gc (fun eq => ne (congrArg Sum.inl eq))
    | inr m =>
      rw [D, ite_eq_right ne]
      exact add_pos_of_nonneg_of_pos
        (add_nonneg (P.hl.dist_nonneg P.gc _ _) (P.stem_nonneg _)) (P.stem_pos m)
  | inr m =>
    rw [D, ite_eq_right ne]
    exact add_pos_of_pos_of_nonneg
      (add_pos_of_nonneg_of_pos (P.hl.dist_nonneg P.gc _ _) (P.stem_pos m))
      (P.stem_nonneg _)

theorem D_le (p q : P.X) :
    P.D p q ≤ distance G l (P.foot p) (P.foot q) + P.stem p + P.stem q := by
  unfold D
  split
  · exact add_nonneg (add_nonneg (P.hl.dist_nonneg P.gc _ _) (P.stem_nonneg _))
      (P.stem_nonneg _)
  · exact le_rfl

theorem D_triangle (p q r : P.X) : P.D p r ≤ P.D p q + P.D q r := by
  by_cases e : p = q
  · rw [e, P.D_self, zero_add]
  by_cases f : q = r
  · rw [f, P.D_self, add_zero]
  apply (P.D_le p r).trans
  rw [D, ite_eq_right e, D, ite_eq_right f]
  linarith only [P.hl.triangle P.gc (P.foot p) (P.foot q) (P.foot r), P.stem_nonneg q]

/-- A local instance for constructions using `dist`. -/
@[instance_reducible]
def metric : MetricSpace P.X where
  dist := P.D
  dist_self := P.D_self
  dist_comm := P.D_comm
  dist_triangle := P.D_triangle
  eq_of_dist_eq_zero := fun e => by_contra fun ne => (P.D_pos ne).ne' e

/-- Contraction onto arbitrarily chosen incident vertices, off the diagonal. -/
theorem project (hx : x ∈ P.cell p) (hy : y ∈ P.cell q) (ne : p ≠ q) :
    distance G l x y ≤ P.D p q := by
  have hp : distance G l x (P.foot p) ≤ P.stem p := P.incident hx
  have hq : distance G l (P.foot q) y ≤ P.stem q := by
    rw [P.hl.dist_symm P.gc]
    exact P.incident hy
  rw [D, ite_eq_right ne]
  linarith only [hp, hq, P.hl.triangle P.gc x (P.foot p) y,
    P.hl.triangle P.gc (P.foot p) (P.foot q) y]

theorem close (hx : x ∈ P.cell p) : P.D p (.inl x) ≤ 2 * coverBound k * P.R p := by
  apply (P.D_le _ _).trans
  change distance G l (P.foot p) x + (coverBound k : ℝ) * P.R p + coverBound k * 0 ≤ _
  rw [P.hl.dist_symm P.gc]
  linarith only [P.incident hx]

/-- An upper bound used along a geodesic. The two incidence points
need not be the centers, so we pay two stems at either end. -/
theorem around (hx : x ∈ P.cell p) (hy : y ∈ P.cell q) :
    P.D p q ≤ distance G l x y + 2 * coverBound k * (P.R p + P.R q) := by
  rw [← P.D_true]
  have hq := P.close hy
  rw [P.D_comm] at hq
  linarith only [P.D_triangle p (.inl x) q, P.D_triangle (.inl x) (.inl y) q,
    P.close hx, hq]

#print axioms stem_nonneg
#print axioms stem_pos
#print axioms D_self
#print axioms D_comm
#print axioms D_true
#print axioms D_nonneg
#print axioms D_pos
#print axioms D_le
#print axioms D_triangle
#print axioms metric
#print axioms project
#print axioms close
#print axioms around

end GNRS.Width.Display
