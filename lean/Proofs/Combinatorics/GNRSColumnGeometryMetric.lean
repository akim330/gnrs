import Proofs.Combinatorics.GNRSColumnGeometryRoute

/-!
# Distance on column representatives

Take the infimum of route lengths between two representatives.
The resulting pseudometric suffices for chart estimates before
identifying points at distance zero. All graph vertex distances
are attained by `Links.vertex_isometry`. We use Mathlib's
`csInf_le`, `le_csInf` and `IsLeast.csInf_eq` for the infima.
-/

noncomputable section
namespace GNRS.Column.Root.Links
open SimpleGraph Problem

variable {V : Type*} {G : SimpleGraph V} {l : V → V → ℝ} {o : V}
  {R : Root G l o} (L : R.Links) {i j : R.Index} {t : ℝ}

/-- Pull back the distance to the disjoint union of columns. -/
def metric (p q : R.Index × ℝ) : ℝ :=
  sInf {r | L.Route p.1 p.2 q.1 q.2 r}

theorem metric_le {p q : R.Index × ℝ} {a : ℝ} (h : L.Route p.1 p.2 q.1 q.2 a) :
    L.metric p q ≤ a :=
  csInf_le ⟨|q.2 - p.2|, fun _ hh => L.height_bound hh⟩ h

variable [Fintype V]

/-- Every point can be reached from every other via a switch chain
at height zero, even when both points lie on free tails. -/
theorem connected (p q : R.Index × ℝ) : ∃ r, L.Route p.1 p.2 q.1 q.2 r := by
  have h : L.Route p.1 0 q.1 0 0 :=
    L.prefix_route (R.reaches_root _) (R.reaches_root _)
      ⟨le_rfl, R.lengths.dist_nonneg R.connected _ _⟩
  exact ⟨_, ((Route.line (L := L) p.1 p.2 0).chain h).chain (.line _ 0 q.2)⟩

theorem le_metric {p q : R.Index × ℝ} {b : ℝ}
    (h : ∀ a, L.Route p.1 p.2 q.1 q.2 a → b ≤ a) : b ≤ L.metric p q :=
  le_csInf (L.connected p q) h

/-- Height is a contraction. -/
theorem height_le (p q : R.Index × ℝ) : |q.2 - p.2| ≤ L.metric p q :=
  L.le_metric fun _ h => L.height_bound h

theorem metric_nonneg (p q : R.Index × ℝ) : 0 ≤ L.metric p q :=
  (abs_nonneg _).trans (L.height_le p q)

theorem metric_symm (p q : R.Index × ℝ) : L.metric p q = L.metric q p :=
  le_antisymm (L.le_metric fun _ h => L.metric_le (L.reverse h))
    (L.le_metric fun _ h => L.metric_le (L.reverse h))

theorem metric_triangle (p q r : R.Index × ℝ) : L.metric p r ≤ L.metric p q + L.metric q r := by
  rw [← sub_le_iff_le_add]
  refine L.le_metric fun a ha => ?_
  rw [sub_le_comm]
  refine L.le_metric fun b hb => ?_
  rw [sub_le_iff_le_add']
  exact L.metric_le (ha.chain hb)

/-- Vertical segments are geodesics. -/
theorem line_metric (c : R.Index) (s t : ℝ) : L.metric (c,s) (c,t) = |t-s| :=
  le_antisymm (L.metric_le (.line c s t)) (L.height_le _ _)

theorem metric_self (p : R.Index × ℝ) : L.metric p p = 0 := by
  obtain ⟨c, t⟩ := p
  simp [L.line_metric]

theorem switch_metric (sw : L.Switch i j t) : L.metric (i,t) (j,t) = 0 :=
  le_antisymm (L.metric_le (.switch sw)) (L.metric_nonneg _ _)

theorem vertex_metric (x y : V) :
    L.metric (.inl x, distance G l o x) (.inl y, distance G l o y) = distance G l x y :=
  (L.vertex_isometry x y).csInf_eq

#print axioms metric_le
#print axioms connected
#print axioms le_metric
#print axioms height_le
#print axioms metric_nonneg
#print axioms metric_symm
#print axioms metric_triangle
#print axioms line_metric
#print axioms metric_self
#print axioms switch_metric
#print axioms vertex_metric

end GNRS.Column.Root.Links
