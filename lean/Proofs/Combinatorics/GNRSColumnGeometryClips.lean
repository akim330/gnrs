import Proofs.Combinatorics.GNRSColumnGeometryGroups

/-!
# Constructing the secondary clips

Use the actual admitted seeds in each narrow component. Whenever
a proposal is live, the point is connected in the broad band to
the fixed group center by a very short path through its nearest
seed. This controls both old chart names, the sign-adjusted
comparison, and the fields needed for packing.
-/

noncomputable section
open scoped Classical
set_option maxRecDepth 4000
namespace GNRS.Column.Root.Contour.Secondary
open SimpleGraph Problem Links.Schedule

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {l : V → V → ℝ} {o : V}
  {R : Root G l o} {D : R.Contour} {F : R.Duo} {r u v : ℝ} {x y : V}
  {I J : Set ℝ} {S : D.Region J} {T : D.Region I} {n : ℕ} {j : Fin (n+1)}
  {A : D.Valid (1/10^70) r false (F 0)} {B : D.Valid (1/10^106) r true (F 1)}
  {H : Secondary A B T J u v j} {σ : Bool}

namespace Active
variable (b : H.Active S σ) (c : H.Component S)

/-- All admitted vertices in the selected narrow component. -/
def seeds : S.Seeds where
  points := b.1.points S σ
  finite := b.1.finite S σ
  nonempty := b.2
  here := by
    rintro w ⟨x,h,_,here,_⟩
    exact here

/-- Use one global value and target, even if the center belongs to
another component. Only the distance to the seed set is local. -/
def clip : S.SecondaryClip r :=
  Region.SecondaryClip.create c.wide H.pos c.thin b.seeds (!b.1.model.base.isOrdered)
    (b.1.model.comparison σ b.1.target) (b.1.model.comparison σ ∘ Region.point)
    (b.1.model.supportAt b.1.target ∘ Region.point)

/-- Ordinary groups use the minorant from the center's chart.
Ordered groups instead use precisely the admission inequality. -/
theorem boundary : (b.clip c).Boundary := by
  constructor
  · intro ordinary w _
    change (!b.1.model.base.isOrdered) = true at ordinary
    exact b.1.model.support_le σ (by simpa using ordinary) b.1.target (Region.point w)
  · intro ordered w hw
    change (!b.1.model.base.isOrdered) = false at ordered
    have o : b.1.model.base.isOrdered = true := by simpa using ordered
    obtain ⟨x,h,_,_,accepted⟩ := hw
    have test := accepted.resolve_left (by simp [o])
    change ∀ z : S.Point, S.Here z.col → dist w z = r/10^8 →
      b.1.model.comparison σ b.1.target - 65*r/10^10 ≤ b.1.model.comparison σ (Region.point z)
    simpa only [Model.comparison,Model.sense,o,ite_true,Region.admits,Group.raw] using test


/-- Reach any point of the proposal from the shared target at cost
at most 10g + R in the broad band. The first part of the path can
leave the narrow band. -/
theorem visit (z : S.Point) (here : S.Here z.col) (dom : (b.clip c).domain z) :
    ∃ s < r/10^7, D.links.Travel I b.1.target.1 b.1.target.2 z.col z.ht s := by
  let w := b.seeds.closest z
  have hw : w ∈ b.1.points S σ := b.seeds.member z
  have cost : dist z w ≤ r/10^8 := dom
  obtain ⟨x,h,eq,inS,_⟩ := hw
  have tail := (c.wide.shortest H.closed' z w here inS).back.enlarge H.sub
  obtain ⟨t,small,path⟩ := b.1.chosen.visit h
  rw [eq] at tail cost
  refine ⟨_,?_,path.join tail⟩
  linarith only [H.pos,small,cost]

theorem close (z : S.Point) (here : S.Here z.col) (dom : (b.clip c).domain z) :
    D.links.metric b.1.target (Region.point z) < r/10^7 := by
  obtain ⟨s,small,path⟩ := b.visit c z here dom
  exact lt_of_le_of_lt (D.links.metric_le path.route) small

/-- In particular all points of the proposal and their radius-r
neighborhood retain the center's old identifier in both systems. -/
theorem names (z : S.Point) (here : S.Here z.col) (dom : (b.clip c).domain z) (s : Fin 2) :
    (F s).name (Region.point z) = (F s).name b.1.target ∧
      (F s).common D.links.metric (Region.point z) r := by
  have near := b.close c z here dom
  have constant := b.1.chosen.1.witness.choose_spec.pair.left s
  have same : (F s).name (Region.point z) = (F s).name b.1.target :=
    constant _ (by change D.links.metric b.1.target _ ≤ _; linarith only [near,H.pos])
  refine ⟨same,fun w hw => Eq.trans ?_ same.symm⟩
  apply constant
  change D.links.metric b.1.target w ≤ _
  linarith only [near,H.pos,hw,D.links.metric_triangle b.1.target (Region.point z) w]


/-- All numerical and chart tests for a secondary batch. -/
theorem eligible (z : S.Point) (here : S.Here z.col) (dom : (b.clip c).domain z) :
    (F 1).name (z.col,z.ht) = b.1.name ∧
      (F 1).common D.links.metric (z.col,z.ht) r ∧
      (b.clip c).old z = (B.model b.1.name).comparison σ (z.col,z.ht) ∧
      |(b.clip c).c - (b.clip c).old z| ≤ r/2 ∧
      ((b.clip c).ordinary = true →
        (b.clip c).L z = (B.model b.1.name).supportAt b.1.target (z.col,z.ht)) := by
  have pair := b.names c z here dom 1
  refine ⟨pair.1,pair.2,rfl,?_,fun _ => rfl⟩
  obtain ⟨s,small,path⟩ := b.visit c z here dom
  have bound := b.1.model.comparison_slope σ (x := b.1.target) (y := Region.point z)
    (path.enlarge b.1.band)
  change |b.1.model.comparison σ b.1.target - b.1.model.comparison σ (Region.point z)| ≤ _
  rw [abs_sub_comm]
  linarith only [small,bound,H.pos]

lemma band : I ⊆ (B.model b.1.name).band := b.1.band

end Active

/-- A cell coin is indexed by its column set, even across components.
Membership in that set suffices to exclude any far partner. -/
theorem Active.outside (b : H.Active S σ) (c : H.Component S)
    (hx : (point R x).2 ∈ I) (mem : Sum.inl x ∈ b.1.1) (hy : (point R y).2 ∈ J)
    (here : S.Here (.inl y)) (far : r ≤ distance G l x y) :
    ¬ (b.clip c).domain (vertex S y hy) := by
  rw [b.1.shape] at mem
  have small : D.links.metric (point R x) (point R b.1.center) < 10*(r/10^14) :=
    Region.cell.small (x := vertex T x hx) (y := vertex T b.1.center (H.sub b.1.chosen.1.first))
      H.wide H.closed H.thin b.1.chosen.1.here mem b.1.chosen.1.member
  intro dom
  have close := b.close c (vertex S y hy) here dom
  change D.links.metric (point R b.1.center) (point R y) < _ at close
  have tri := D.links.metric_triangle (point R x) (point R b.1.center) (point R y)
  have lower : r ≤ D.links.metric (point R x) (point R y) :=
    far.trans_eq (D.links.vertex_metric x y).symm
  linarith only [small,close,tri,lower,H.pos]

/-- The same cell coin can control proposals on several narrow
components. No such proposal reaches a far partner of any member. -/
theorem Active.off (b : H.Active S σ) (c : H.Component S)
    (h : H.Suitable x) (eq : b.1.1 = H.key x) (hy : (point R y).2 ∈ J)
    (here : S.Here (.inl y)) (far : r ≤ distance G l x y) :
    ¬ (b.clip c).domain (vertex S y hy) :=
  b.outside c (H.sub h.first) (by rw [eq]; exact h.member) hy here far

namespace Suitable
variable (h : H.Suitable x) (c : H.Component S) (here : S.Here (.inl x))
  (accepted : (oldAt B x).Accepts h.group.raw r (vertex S x h.first) σ)

/-- Membership in the actual finite set supplied to interpolation. -/
lemma seed : vertex S x h.first ∈ ((h.active here accepted).clip c).F.points :=
  ⟨x,h.has,rfl,here,h.has.model ▸ accepted⟩

/-- The chosen group's coin is among the coins incident to its seed. -/
lemma domain : ((h.active here accepted).clip c).domain (vertex S x h.first) := by
  unfold Region.SecondaryClip.domain
  rw [Region.Seeds.at_seed _ (h.seed c here accepted)]
  have := H.pos
  positivity

/-- The three hypotheses used for secondary payment. -/
theorem raised_data :
    let M := (h.active here accepted).clip c
    let w := vertex S x h.first
    w ∈ M.F.points ∧ M.old w ≤ M.c + 60*r/10^14 ∧
      (M.ordinary = true → M.c - 10*r/10^14 ≤ M.L w) := by
  refine ⟨h.seed c here accepted,?_,?_⟩
  · change h.group.model.comparison σ (point R x) ≤
      h.group.model.comparison σ h.group.target + 60*r/10^14
    have close := h.near
    rw [h.has.model,Group.raw,← h.group.model.comparison_diff σ] at close
    linarith only [(abs_le.mp close).2]
  · intro ordinary
    change (!h.group.model.base.isOrdered) = true at ordinary
    exact h.has.support σ (by simpa using ordinary)

/-- A partner in the same component is outside this proposal. -/
theorem elsewhere (hy : S.Here (.inl y)) (hxy : D.Survives F r J T x y A) :
    ¬ ((h.active here accepted).clip c).domain (vertex S y hxy.second) :=
  (h.active here accepted).off c h rfl hxy.second hy hxy.pair.far

end Suitable

#print axioms Active.seeds
#print axioms Active.clip
#print axioms Active.boundary
#print axioms Active.visit
#print axioms Active.close
#print axioms Active.names
#print axioms Active.eligible
#print axioms Active.band
#print axioms Active.outside
#print axioms Active.off
#print axioms Suitable.seed
#print axioms Suitable.domain
#print axioms Suitable.raised_data
#print axioms Suitable.elsewhere

end GNRS.Column.Root.Contour.Secondary
