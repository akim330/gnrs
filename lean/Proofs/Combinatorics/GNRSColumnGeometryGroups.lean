import Proofs.Combinatorics.GNRSColumnCatalog
import Proofs.Combinatorics.GNRSColumnGeometrySupport
import Proofs.Combinatorics.GNRSColumnSeparationPayment

/-!
# Secondary groups from actual surviving pairs

Fix the broad component, the two height bands and the shift of the
width-g radial layers (g = r/10^14). Group the suitable endpoints by
the actual set of columns in their layer component. This is done
*before* looking at narrow components or at the orientation coin,
so the chart, support target and group identity are shared by all the
resulting clips. See the pinned `secondary.tex`.
-/

noncomputable section
open scoped Classical
set_option maxRecDepth 4000
namespace GNRS.Column.Root.Contour
open SimpleGraph Problem Links.Schedule

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {l : V → V → ℝ} {o : V}
  {R : Root G l o} {D : R.Contour} {F : R.Duo} {r u v : ℝ} {x y : V}
  {I J : Set ℝ} {S : D.Region J} {T : D.Region I} {n : ℕ} {j : Fin (n+1)}
  {A : D.Valid (1/10^70) r false (F 0)} {B : D.Valid (1/10^106) r true (F 1)}

/-- Fixed parameters for the entire collection of narrow components
in one broad component. The caps apply to the old main formulas. -/
structure Secondary (A : D.Valid (1/10^70) r false (F 0))
    (_B : D.Valid (1/10^106) r true (F 1)) (T : D.Region I)
    (J : Set ℝ) (u v : ℝ) (_j : Fin (n+1)) : Prop where
  pos : 0 < r
  broad : I = Set.Icc u (u + r/10^64)
  narrow : J = Set.Icc v (v + r/10^100)
  sub : J ⊆ I
  wide : T.Wide
  width : T.a = r/10^64
  room : r < T.B
  caps : ∀ x i h cap hh hp, (oldAt A x).base = Base.cone i h cap hh hp → cap ≤ T.B

namespace Secondary
variable (H : Secondary A B T J u v j)

lemma closed (H : Secondary A B T J u v j) : IsClosed I := by
  rw [H.broad]; exact isClosed_Icc

lemma closed' (H : Secondary A B T J u v j) : IsClosed J := by
  rw [H.narrow]; exact isClosed_Icc

lemma thin (H : Secondary A B T J u v j) : 1000*T.a ≤ r/10^14 := by
  linarith only [H.width,H.pos]

lemma short (H : Secondary A B T J u v j) (a : ℝ) (ha : a ∈ J) (b : ℝ) (hb : b ∈ J) :
    |a-b| ≤ r/10^100 := by
  rw [H.narrow,Set.mem_Icc] at ha hb
  exact abs_le.mpr ⟨by linarith only [ha.1,hb.2],by linarith only [ha.2,hb.1]⟩

/-- Use the half-open layer containing the column's radial value. -/
def layer (_H : Secondary A B T J u v j) (i : R.Index) :=
  Tiling.low (r/10^14) j (T.b i)

def key (x : V) := T.cell (H.layer (.inl x)) (r/10^14) (.inl x)

/-- A partner is required, but need not be padded or in this
component. All descent tests refer to the same broad height band. -/
structure Suitable (x : V) : Prop where
  here : T.Here (.inl x)
  padded : T.padded (H.layer (.inl x)) (r/10^14) (r/10^14/50) (.inl x)
  broad : Region.Plateau r (1/10^70) u (point R x).2
  narrow : Region.Plateau r (1/10^106) v (point R x).2
  witness : ∃ y, D.Survives F r J T x y A

/-- Only nonempty groups receive a center and proposals. -/
abbrev Group := {c : Set R.Index // ∃ x, H.Suitable x ∧ H.key x = c}

variable {H}

lemma Suitable.first (h : H.Suitable x) : (point R x).2 ∈ J := h.witness.choose_spec.first

lemma Suitable.member (h : H.Suitable x) : Sum.inl x ∈ H.key x :=
  h.padded.member (by have := H.pos; positivity)

lemma layer_eq (h : Sum.inl y ∈ H.key x) : H.layer (.inl y) = H.layer (.inl x) := by
  apply congrArg (Tiling.edge (r/10^14) j)
  exact (Tiling.index_iff (by have := H.pos; positivity) j _ _).mpr (Region.cell.layer h)

lemma key_eq (h : Sum.inl y ∈ H.key x) : H.key y = H.key x := by
  unfold key
  rw [layer_eq h]
  exact (Region.cell.eq h).symm


namespace Group
variable (g : H.Group)

/-- Pick once from all suitable endpoints in the cell, before
restricting to a narrow component. -/
def center := g.property.choose

def target := point R g.center

def name := (F 1).name g.target

def model := oldAt B g.center

def raw := g.model.raw g.target

def Has (x : V) := H.Suitable x ∧ H.key x = g.val

lemma chosen : g.Has g.center := g.property.choose_spec

lemma shape : g.val = H.key g.center := g.chosen.2.symm

variable {g}

lemma Has.mem (h : g.Has x) : Sum.inl x ∈ H.key g.center := by
  rw [← g.shape,← h.2]
  exact h.1.member

lemma Has.layer (h : g.Has x) : H.layer (.inl x) = H.layer (.inl g.center) :=
  layer_eq h.mem

lemma Has.visit (h : g.Has x) (k : g.Has y) :
    ∃ s < 10*r/10^14, D.links.Travel I
      (point R x).1 (point R x).2 (point R y).1 (point R y).2 s := by
  let a := vertex T x (H.sub h.1.first)
  let b := vertex T y (H.sub k.1.first)
  refine ⟨dist a b,?_,H.wide.shortest H.closed a b h.1.here k.1.here⟩
  rw [mul_div_assoc]
  exact Region.cell.diameter (x := a) (y := b) H.thin g.chosen.1.here h.mem k.mem

lemma Has.close (h : g.Has x) (k : g.Has y) :
    D.links.metric (point R x) (point R y) < 10*r/10^14 := by
  obtain ⟨_,small,path⟩ := h.visit k
  exact lt_of_le_of_lt (D.links.metric_le path.route) small

lemma Has.same (h : g.Has x) (s : Fin 2) :
    (F s).name (point R x) = (F s).name g.target := by
  apply g.chosen.1.witness.choose_spec.pair.left
  exact le_trans (g.chosen.close h).le (by linarith only [H.pos])

lemma Has.model (h : g.Has x) : oldAt B x = g.model :=
  congrArg B.model (h.same 1)

variable (g)

/-- The center's radius-five eligibility includes a vertical interval
large enough to cover the entire broad band. -/
lemma band : I ⊆ g.model.band := by
  intro t ht
  apply g.chosen.1.witness.choose_spec.pair.old_band B
  have a := T.band.width _ ht
  rw [abs_sub_comm] at a
  linarith only [a,T.band.width _ (H.sub g.chosen.1.first),H.width,H.pos,
    abs_sub_le t T.m (point R g.center).2]

variable {g}

/-- The raw center comparison used by the two-sign admission test. -/
lemma Has.near (h : g.Has x) : |(oldAt B x).raw (point R x) - g.raw| ≤ 60*r/10^14 := by
  obtain ⟨_,small,path⟩ := g.chosen.visit h
  rw [h.model]
  have b := g.model.comparison_slope true (x := g.target) (y := point R x) (path.enlarge g.band)
  rw [g.model.comparison_diff] at b
  unfold raw
  linarith only [b,small,H.pos]


/-- At a member the ordinary minorant is close to its value at
the shared target. This uses unit slope, never the factor four. -/
lemma Has.support (h : g.Has x) (σ : Bool) (ordinary : g.model.base.isOrdered = false) :
    g.model.comparison σ g.target - 10*r/10^14 ≤ g.model.supportAt g.target (point R x) := by
  obtain ⟨_,small,path⟩ := g.chosen.visit h
  have b := g.model.support_slope (x := g.target) (y := point R x) g.target (path.enlarge g.band)
  rw [g.model.support_eq σ ordinary] at b
  linarith only [(abs_le.mp b).1,small]

variable (g)

/-- Admission is tested separately for each seed. The sign is common
to every group, and only used by ordered charts. -/
def points (S : D.Region J) (σ : Bool) : Set S.Point :=
  {w | ∃ x, ∃ h : g.Has x, w = vertex S x h.1.first ∧ S.Here w.col ∧
    g.model.Accepts g.raw r w σ}

lemma finite (S : D.Region J) (σ : Bool) : (g.points S σ).Finite := by
  refine (Set.finite_range (fun x : {x // g.Has x} => vertex S x.val x.property.1.first)).subset ?_
  rintro w ⟨x,h,rfl,_⟩
  exact ⟨⟨x,h⟩,rfl⟩

end Group

variable (H)

/-- The same indexing type works on all components, restricted to
groups that supply at least one admitted seed on this component. -/
abbrev Active (S : D.Region J) (σ : Bool) := {g : H.Group // (g.points S σ).Nonempty}

/-- A current narrow component with the canonical geometry. -/
structure Component (_H : Secondary A B T J u v j) (S : D.Region J) : Prop where
  wide : S.Wide
  width : S.a = r/10^100
  room : r < S.B

lemma component {M : ℝ} (C : Catalog D J (r/10^100) M) (hr : r ≤ M) (i : R.Index) :
    H.Component (C.get i) :=
  ⟨C.wide i,C.width i,lt_of_le_of_lt hr (C.tall i)⟩

variable {H} {σ : Bool}

lemma Component.thin (c : H.Component S) : 10^6*S.a ≤ 1/10*(r/10^11/8) := by
  linarith only [H.pos,c.width]


/-- Every suitable vertex is assigned to its exact group. -/
def Suitable.group (h : H.Suitable x) : H.Group := ⟨H.key x,x,h,rfl⟩

lemma Suitable.has (h : H.Suitable x) : h.group.Has x := ⟨h,rfl⟩

/-- Each assignment uses the old chart of the vertex itself, sharing
the reference value across all narrow components. -/
lemma Suitable.near (h : H.Suitable x) :
    |(oldAt B x).raw (point R x) - h.group.raw| ≤ 60*r/10^14 :=
  h.has.near

def Suitable.active (h : H.Suitable x) (here : S.Here (.inl x))
    (accepted : (oldAt B x).Accepts h.group.raw r (vertex S x h.first) σ) : H.Active S σ :=
  ⟨h.group,vertex S x h.first,x,h.has,rfl,here,h.has.model ▸ accepted⟩


#print axioms closed
#print axioms closed'
#print axioms thin
#print axioms short
#print axioms Suitable.first
#print axioms Suitable.member
#print axioms layer_eq
#print axioms key_eq
#print axioms Group.chosen
#print axioms Group.shape
#print axioms Group.Has.mem
#print axioms Group.Has.layer
#print axioms Group.Has.visit
#print axioms Group.Has.close
#print axioms Group.Has.same
#print axioms Group.Has.model
#print axioms Group.band
#print axioms Group.Has.near
#print axioms Group.Has.support
#print axioms Group.finite
#print axioms component
#print axioms Component.thin
#print axioms Suitable.group
#print axioms Suitable.has
#print axioms Suitable.near
#print axioms Suitable.active

end Secondary
end GNRS.Column.Root.Contour
