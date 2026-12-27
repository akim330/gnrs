import Proofs.Combinatorics.GNRSColumnSeparationPayment
import Proofs.Combinatorics.GNRSColumnChartTiling
import Proofs.Combinatorics.GNRSColumnChartIncrement

/-!
# Either an endpoint is admitted or an actual increment pays

The one-step alternative is deterministic. Both endpoint groups are
allowed to have distinct reference values and distinct narrow
components. The sign in the second alternative is a single physical
sign for the actual simultaneous operation on the two planes.
-/

noncomputable section
set_option maxRecDepth 4000
namespace GNRS.Column.Root.Contour.Eligible
open SimpleGraph Problem Links.Schedule

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {l : V → V → ℝ} {o : V}
  {R : Root G l o} {D : R.Contour} {F : R.Duo} {r c e : ℝ} {x y : V}
  {J : Set ℝ} {S T : D.Region J}

variable (E : D.Eligible F r x y)
include E

/-- No point of a different name lies within one scale of the
endpoint. This also applies to a plane with empty exterior. -/
lemma full :
    Ordered.factor D.links.metric (Valid.exterior (F 1) ((F 1).name (point R x)))
      r (point R x) = 1 := by
  refine le_antisymm (Ordered.factor_bounds D.links.metric_nonneg _ E.pos _).2.1 ?_
  rw [Ordered.factor,le_div_iff₀ E.pos,one_mul]
  refine le_csInf (Set.insert_nonempty ..) ?_
  rintro t (rfl | ⟨z,hz,rfl⟩)
  · exact le_rfl
  by_contra! h
  exact hz (E.left 1 z (by linarith only [E.pos,h]))

/-- The old band contains an actual shortest path of the two
representatives, irrespective of their new narrow components. -/
lemma old_path (B : D.Valid (1/10^106) r true (F 1)) :
    D.links.Travel (oldAt B x).band (point R x).1 (point R x).2
      (point R y).1 (point R y).2 (distance G l x y) := by
  have p := D.links.shortest (point R x) (point R y)
  rw [show D.links.metric (point R x) (point R y) = distance G l x y
    from D.links.vertex_metric _ _] at p
  exact p.in_band fun _ ht => E.old_band B (by linarith only [ht,E.pos,E.near])

variable (A : D.Valid (1/10^70) r false (F 0)) (B : D.Valid (1/10^106) r true (F 1))

omit E in
/-- Remove the exterior factor of an increment, using the same fixed
arc at both endpoints. -/
lemma physical {arc : D.Arc (oldAt B x).band} {steps : D.Corrections}
    (ordered : (oldAt B x).base = .ordered arc steps)
    {z : V} (same : oldAt B z = oldAt B x)
    (one : Ordered.factor D.links.metric (Valid.exterior (F 1) ((F 1).name (point R z)))
      r (point R z) = 1) (sign : Bool) :
    (increment F A B sign).P 1 (point R z) = (F 1).field (point R z) +
      orderedMove (1/10^106) r (arc.coord (point R z)) 1 sign := by
  change (B.advance sign).field (point R z) = _
  rw [← sub_eq_iff_eq_add',B.amount]
  change (oldAt B z).base.change _ _ _ _ _ = _
  rw [same,ordered,Base.change,one]

/-- A gain in the comparison of the two ordered coordinates produces
a numerical signal well above the payment threshold. -/
lemma increment_pays {arc : D.Arc (oldAt B x).band} {steps : D.Corrections}
    (ordered : (oldAt B x).base = .ordered arc steps) (sign : Bool)
    (gain : (2*(1/10^106)/10^32)*r ≤
      |((F 1).field (point R x) + orderedMove (1/10^106) r (arc.coord (point R x)) 1 sign) -
       ((F 1).field (point R y) + orderedMove (1/10^106) r (arc.coord (point R y)) 1 sign)|) :
    D.links.Pays r (1/10^160) F (increment F A B sign).P x y ∧
    D.links.Pays r (1/10^160) F (increment F A B sign).P y x := by
  refine E.paid (s := 1) ?_
  rw [physical A B ordered rfl E.full sign,
    physical A B ordered (E.same_model B) E.reverse.full sign]
  linarith only [gain,E.pos]

/-- If the two reference comparisons are accurate, either some sign
admits an endpoint, or simultaneous increment of the old charts pays.
Both reference values are measured before choosing the orientation. -/
theorem alternative
    (hx : (point R x).2 ∈ J) (hy : (point R y).2 ∈ J)
    (wide : S.Wide) (other : T.Wide) (closed : IsClosed J)
    (hw : S.Here (.inl x)) (hv : T.Here (.inl y))
    (thin : ∀ h ∈ J, |h - (point R x).2| ≤ r/10^14)
    (var : |(oldAt B x).raw (point R x) - c| ≤ 60*r/10^14)
    (vary : |(oldAt B y).raw (point R y) - e| ≤ 60*r/10^14) :
    (∃ sign, (oldAt B x).Accepts c r (vertex S x hx) sign ∨
      (oldAt B y).Accepts e r (vertex T y hy) sign) ∨
    ∃ sign, D.links.Pays r (1/10^160) F (increment F A B sign).P x y ∧
      D.links.Pays r (1/10^160) F (increment F A B sign).P y x := by
  rw [E.same_model B] at vary ⊢
  cases h : (oldAt B x).base with
  | zero => exact .inl ⟨true,.inl (.inl (by rw [h]; rfl))⟩
  | cone => exact .inl ⟨true,.inl (.inl (by rw [h]; rfl))⟩
  | ordered arc steps =>
    have light : arc.Light (oldAt B x).raw := by
      intro a b t p
      rw [Model.raw,h]
      exact Base.ordered_error arc steps (x := a) (y := b) p
    have sub : J ⊆ (oldAt B x).band := fun t ht =>
      E.old_band B (by linarith only [thin t ht,E.pos])
    have far : r ≤ D.links.metric (point R x) (point R y) := by
      rw [point,point,D.links.vertex_metric]
      exact E.far
    rcases Region.ordered_alternative (w := vertex S x hx) (v := vertex T y hy)
      (c := c) (e := e) (κ := 1/10^106) wide other closed hw hv E.pos sub thin light
      var vary far E.near.le (E.old_path B) (E.secondary_cut B)
      ((F 1).field (point R x)) ((F 1).field (point R y)) (by norm_num)
      with ⟨sign,hx | hy⟩ | ⟨sign,gain⟩
    · exact .inl ⟨sign,.inl (.inr hx)⟩
    · exact .inl ⟨sign,.inr (.inr hy)⟩
    exact .inr ⟨sign,E.increment_pays A B h sign gain⟩

#print axioms full
#print axioms old_path
#print axioms physical
#print axioms increment_pays
#print axioms alternative

end GNRS.Column.Root.Contour.Eligible
