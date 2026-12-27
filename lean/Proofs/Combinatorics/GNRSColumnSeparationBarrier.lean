import Proofs.Combinatorics.GNRSColumnSeparationSurvives

/-!
# A low separating tip pays in the idle mode

In the chart of a surviving pair, use the sign equal to that chart's
orientation. This makes the old comparison field enter with a positive
coefficient. The narrow-band width is smaller than its required drop,
including the error between the two endpoint fields. Thus a separating
tip gives a quantitative `Links.Pays.tip` in either order of the pair.

This checks the data of `Region.Seed` for the actual pairs surviving
the geometric tests. It also constructs their old comparison field from
the original chart, ruling out a constant chart by descent.
-/

noncomputable section
-- Physical constants include powers of ten up to 160.
set_option maxRecDepth 4000
namespace GNRS.Column.Root.Contour
open SimpleGraph Problem Links.Schedule

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {l : V → V → ℝ} {o : V}
  {R : Root G l o} {D : R.Contour} {F : R.Duo} {r κ : ℝ} {x y : V}
  {I J : Set ℝ} {S : D.Region I} {A : D.Valid (1/10^70) r false (F 0)}

/-- On the label sign matching the orientation the raw comparison has
positive coefficient, irrespective of how the chart came into being. -/
lemma Valid.oriented {s : Fin 2} {flag : Bool} (B : D.Valid κ r flag (F s))
    {v : R.Index × ℝ} (same : (F s).name v = (F s).name (point R x)) :
    withSign (oldAt B x).orientation ((F s).field v) =
      withSign (oldAt B x).orientation (oldAt B x).offset + κ*(oldAt B x).raw v := by
  rw [B.field v,same]
  change withSign _ ((oldAt B x).field κ v) = _
  rw [Model.field]
  cases (oldAt B x).orientation <;> simp [withSign,add_comm]

namespace Eligible
variable (E : D.Eligible F r x y)
include E

/-- The whole short vertical interval around x lies in the band of
every old formula there. This applies also to the initial chart. -/
lemma old_band {s : Fin 2} {flag : Bool} (B : D.Valid κ r flag (F s)) {t : ℝ}
    (height : |t-(point R x).2| ≤ 5*r) : t ∈ (oldAt B x).band := by
  have same := E.left s ((point R x).1,t) (by
    rw [show D.links.metric (point R x) ((point R x).1,t) = |t-(point R x).2|
      from D.links.line_metric ..]
    exact height)
  have h := B.mem ((point R x).1,t)
  rw [same] at h
  exact h

/-- A genuine low tip in the common narrow band is impossible: its
two heights are dominated by both field gains. -/
lemma no_low (A : D.Valid (1/10^70) r false (F 0)) {v : R.Index × ℝ}
    (near : D.links.metric (point R x) v ≤ r)
    (first : |(point R x).2-v.2| ≤ r/10^100) (second : |(point R y).2-v.2| ≤ r/10^100)
    (bar : D.links.Barrier x y v) (rev : D.links.Barrier y x v) :
    (oldAt A x).raw (point R x) - r/10^20 ≤ (oldAt A x).raw v := by
  by_contra! drop
  let sign := (oldAt A x).orientation
  let t := fun z : R.Index × ℝ => z.2 + withSign sign (idle F 0 z)
  have tip := E.left 0 v (by linarith only [near,E.pos])
  have tx : 2*(1/10^160)*r ≤ t (point R x) - t v := by
    dsimp only [t,sign,idle]
    rw [A.oriented (x := x) (F := F) (s := 0) (v := point R x) rfl,A.oriented tip]
    linarith only [E.pos,drop,(abs_le.mp first).1]
  have ty : 2*(1/10^160)*r ≤ t (point R y) - t v := by
    dsimp only [t,sign,idle]
    rw [A.oriented (E.same 0),A.oriented tip]
    linarith only [E.pos,drop,(abs_le.mp (E.main_cut A)).2,(abs_le.mp second).1]
  rcases E.unpaid with l | h
  · apply l
    refine .tip v bar (E.same 0) tip sign ?_
    rintro _ (e|e)
    · rw [e]; exact tx
    · rw [Set.mem_singleton_iff.mp e]; exact ty
  · apply h
    refine .tip v rev (E.same 0).symm (tip.trans (E.same 0).symm) sign ?_
    rintro _ (e|e)
    · rw [e]; exact ty
    · rw [Set.mem_singleton_iff.mp e]; exact tx

end Eligible

namespace Survives
variable (H : D.Survives F r J S x y A)
include H

/-- Obtain the old distance field on the whole broad band. An ordered
chart is not permitted in A, and a constant chart cannot descend. -/
theorem exists_old (thin : S.a ≤ 5*r)
    (cap : ∀ i h B hh hp, (oldAt A x).base = Base.cone i h B hh hp → B ≤ S.B) :
    ∃ P : S.Old, P.field = (oldAt A x).raw ∘ Region.point := by
  have sub : I ⊆ (oldAt A x).band := by
    intro t ht
    apply H.pair.old_band A
    have hi := S.band.width _ ht
    rw [abs_sub_comm] at hi
    linarith only [thin,hi,S.band.width _ (H.nested H.first),abs_sub_le t S.m (point R x).2]
  cases e : (oldAt A x).base with
  | zero =>
    exfalso
    apply H.down.nonconstant H.pair.pos
    intro y
    simp only [Function.comp_apply,Model.raw,e,Base.raw]
  | ordered arc steps =>
    have main := A.ordered (point R x)
    exact (Bool.false_ne_true (main (by
      change (oldAt A x).base.isOrdered = true
      rw [e]; rfl))).elim
  | cone i h B hh hp =>
    refine ⟨⟨(oldAt A x).band,(oldAt A x).closed,sub,i,h,B,hp.le,cap i h B hh hp e⟩,?_⟩
    funext z
    rw [Function.comp_apply,Model.raw,e]
    rfl

/-- Verification of the actual seed test at any fixed representative.
The two possible orderings of the vertex pair are both covered by
the barrier lemma. -/
theorem seed (width : ∀ a ∈ J, ∀ b ∈ J, |a-b| ≤ r/10^100)
    (P : S.Old) (eq : P.field = (oldAt A x).raw ∘ Region.point) :
    Region.Seed P J r (vertex S x (H.nested H.first)) (vertex S y (H.nested H.second)) := by
  refine ⟨?_,?_,eq.symm ▸ H.down,eq.symm ▸ H.partner,⟨x,y,rfl,rfl,?_⟩⟩
  · exact H.pair.far.trans_eq (D.links.vertex_metric x y).symm
  · rw [eq]
    change (oldAt A x).raw (point R y) ≤ (oldAt A x).raw (point R x) + r/10^27
    linarith only [(abs_le.mp (H.pair.main_cut A)).1]
  · intro u hu bar rev near
    rw [eq]
    exact H.pair.no_low A near (width _ H.first _ hu) (width _ H.second _ hu) bar rev

/-- A point serving as a witness for two nearby seeds forces the same
old model on both. This is how one comparison profile serves the
entire packing argument. -/
lemma common {v w : V} (other : D.Survives F r J S v w A) {z : R.Index × ℝ}
    (left : D.links.metric (point R x) z ≤ 5*r) (right : D.links.metric (point R v) z ≤ 5*r) :
    oldAt A v = oldAt A x :=
  congrArg A.model ((other.pair.left 0 z right).symm.trans (H.pair.left 0 z left))

end Survives

#print axioms Valid.oriented
#print axioms Eligible.old_band
#print axioms Eligible.no_low
#print axioms Survives.exists_old
#print axioms Survives.seed
#print axioms Survives.common

end GNRS.Column.Root.Contour
