import Proofs.Combinatorics.GNRSColumnChartSecondaryEdit
import Proofs.Combinatorics.GNRSColumnGeometryBatch
import Proofs.Combinatorics.GNRSColumnTiles
import Proofs.Combinatorics.GNRSColumnJoint

/-!
# Running the secondary clipping rule across the tiling

The narrow band chooses its broad band at the narrow lower endpoint.
If containment fails, the proposal list is empty. Otherwise the fixed
broad component is the one containing the narrow component's origin.
In particular, the groups, targets, and eligibility tests do not depend
on a later choice of representative within the narrow component.
-/

noncomputable section
open scoped Classical
set_option maxRecDepth 4000
namespace GNRS.Column.Root.Contour
open SimpleGraph Problem Separation Links.Schedule Interpolation Competition
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {l : V → V → ℝ} {o : V}
  {R : Root G l o} {D : R.Contour} {F : R.Duo} {r M : ℝ} {x y : V}
  {n : ℕ} {j : Fin (n+1)} {σ : Bool} {coins : Set R.Index → Bool}
  {A : D.Valid (1/10^70) r false (F 0)} {B : D.Valid (1/10^106) r true (F 1)}
  {P : Tiles D M (r/10^64) n} {T : Tiles D M (r/10^100) n}

/-- A simultaneous secondary update at one scale, before drawing
any interpolation noise. The common cap dominates all used cones. -/
structure SecondaryRun (A : D.Valid (1/10^70) r false (F 0))
    (_B : D.Valid (1/10^106) r true (F 1)) (_P : Tiles D M (r/10^64) n)
    (_T : Tiles D M (r/10^100) n) (_j : Fin (n+1)) (_σ : Bool)
    (_coins : Set R.Index → Bool) : Prop where
  pos : 0 < r
  hm : 0 < n
  room : r ≤ M
  caps : ∀ x i h cap hh hp, (oldAt A x).base = Base.cone i h cap hh hp → cap ≤ M

namespace SecondaryRun

/-- A component's finite proposal and noise indices may both vary
with its geometry. The packing witness may vary with the point. -/
structure Plan (B : D.Valid (1/10^106) r true (F 1)) {J : Set ℝ} (S : D.Region J)
    (v : ℝ) (n : ℕ) (σ : Bool) where
  K : Type u
  N : Type u
  finiteK : Fintype K
  finiteN : Fintype N
  batch : Region.SecondaryBatch B S K N n v
  sign : batch.σ = σ
  packing : ∀ w : S.Point, S.Here w.col → ∃ I : Set ℝ, ∃ U : D.Region I,
    ∃ sub : J ⊆ I, ∃ L : U.Old, U.a ≤ r/10^20 ∧ r < U.B ∧
      Nonempty (Region.SecondaryClip.Surviving L sub batch.clip w)

attribute [instance] Plan.finiteK Plan.finiteN

variable (H : SecondaryRun A B P T j σ coins)

/-- Select the broad tile once for each narrow level. -/
def outer (_H : SecondaryRun A B P T j σ coins) (k : T.Levels) := P.idx (T.low k.val)
def broad (z : T.Site) := (P.catalog (H.outer z.1)).get z.2.val
def Nested (k : T.Levels) : Prop := T.band k.val ⊆ P.band (H.outer k)


/-- The common frame, before assigning any groups. -/
theorem frame (z : T.Site) (sub : H.Nested z.1) :
    Secondary A B (H.broad z) (T.band z.1) (P.low (H.outer z.1)) (T.low z.1) j where
  pos := H.pos
  broad := rfl
  narrow := rfl
  sub := sub
  wide := (P.catalog _).wide _
  width := (P.catalog _).width _
  room := lt_of_le_of_lt H.room ((P.catalog _).tall _)
  caps x i h cap hh hp eq := (H.caps x i h cap hh hp eq).trans ((P.catalog _).tall _).le

theorem component (z : T.Site) (sub : H.Nested z.1) :
    (H.frame z sub).Component (T.piece z) :=
  (H.frame z sub).component (T.catalog z.1) H.room z.2.val

/-- The occupied case uses exactly the thinned proposals and
disjoint input blocks from this component. -/
def active (z : T.Site) (sub : H.Nested z.1) :
    Plan B (T.piece z) (T.low z.1) n σ where
  K := (H.frame z sub).Kept (T.piece z) σ coins
  N := (H.component z sub).Inputs σ coins
  finiteK := inferInstance
  finiteN := inferInstance
  batch := (H.component z sub).assigned σ coins H.hm
  sign := rfl
  packing w hw := by
    let c := H.component z sub
    obtain ⟨L,ok⟩ := c.batch_surviving σ coins H.hm
      (c.slots σ coins n) (c.independent σ coins n) hw
    exact ⟨_,H.broad z,sub,L,by linarith only [(H.frame z sub).width,H.pos],
      (H.frame z sub).room,ok⟩


/-- An empty batch means no proposal can win, even at a shared band
end. The vacuous packing test may use the narrow region itself. -/
def empty (H : SecondaryRun A B P T j σ coins) (z : T.Site) : Plan B (T.piece z) (T.low z.1) n σ where
  K := PEmpty
  N := PEmpty
  finiteK := inferInstance
  finiteN := inferInstance
  batch := {
    band := by unfold Tiles.band; congr 2; ring
    hm := H.hm
    σ := σ
    clip := fun b => nomatch b
    slots := fun b => nomatch b
    key := fun b => nomatch b
    target := fun b => nomatch b
    independent := fun b => nomatch b
    boundary := fun b => nomatch b
    eligible := fun b => nomatch b
  }
  sign := rfl
  packing w _ := by
    have tall := lt_of_le_of_lt H.room (T.tall z)
    let L : (T.piece z).Old := ⟨T.band z.1,isClosed_Icc,Set.Subset.rfl,z.2.val,
      T.low z.1,0,le_rfl,(H.pos.trans tall).le⟩
    exact ⟨_,T.piece z,Set.Subset.rfl,L,by linarith only [T.size z,H.pos],tall,⟨{
      layer := fun b => nomatch b
      witness := fun b => nomatch b
      padded := fun b => nomatch b
      distinct := fun b => nomatch b
    }⟩⟩

/-- No groups are processed unless the narrow band is nested. -/
def plan (z : T.Site) : Plan B (T.piece z) (T.low z.1) n σ :=
  if h : H.Nested z.1 then H.active z h else H.empty z

abbrev I (z : T.Site) := (H.plan z).N
abbrev ι (z : T.Site) := (H.plan z).K × Region.Branch R

/-- The actual winning branch on the component's full finite table. -/
def award (z : T.Site) (a : Noises (H.I z) n) : Award D (H.ι z) :=
  (H.plan z).batch.award (by norm_num) a


/-- The local ball estimate is uniform, even in an empty component.
The packing theorem is applied at its one actual representative. -/
theorem persistence (z : T.Site) (x : R.Index × ℝ) {t : ℝ}
    (ht : 0 ≤ t) (rad : t ≤ r/10^58) (same : (F 1).common D.links.metric x t)
    (here : (T.piece z).Here x.1)
    (window : ∀ h, |h-x.2| ≤ t → h ∈ T.band z.1) :
    mass Separation.uniform (fun a => ∃ y, D.links.metric x y ≤ t ∧
      (H.award z a).pick x ≠ (H.award z a).pick y) ≤
      ((1600000002 : ℝ) * (6*(Region.generations (1/10)+1)+2 : ℕ) + 1)^2 *
        (4*(t/(1/10^106)) + r/n) / (r/10^56) := by
  obtain ⟨_,_,sub,L,thin,tall,⟨ok⟩⟩ :=
    (H.plan z).packing ((T.piece z).view window (D.links.origin x ht)) here
  exact (H.plan z).batch.persistence (by norm_num) H.pos (by norm_num) (T.wide z)
    (by linarith only [T.size z,H.pos]) ht rad same here window ok thin tall


/-- The shield makes every nontrivial winner strictly interior to the
assigned height interval. This establishes the tiling location, even
at endpoints shared with a neighboring interval. -/
lemma located (z : T.Site) (a : Noises (H.I z) n) {x : R.Index × ℝ} {i : H.ι z}
    (win : (H.award z a).pick x = some i) : T.loc x = some z := by
  obtain ⟨here,inside⟩ := (H.plan z).batch.support (by norm_num) a H.pos win
  have eq : (1:ℝ)/10^106*10^6*r = r/10^100 := by ring
  rw [eq] at inside
  exact T.loc_of_interior z inside here

/-- Simultaneous support, legality, and direction of the whole family.
The direction is fixed across all components. -/
theorem joint (s : ℝ) (a : ∀ z, Noises (H.I z) n) :
    Joint B s σ T.loc (fun z => H.award z (a z)) where
  supported z _ _ h := H.located z (a z) h
  allowed z _ _ h := (H.plan z).batch.allowed (by norm_num) (a z) h
  inside z _ _ h := (H.plan z).batch.inside (by norm_num) (a z) h
  direction z x := by
    have h := (H.plan z).batch.sign (by norm_num) (a z) x
    rw [(H.plan z).sign] at h
    exact h
  edit z := (H.plan z).batch.edit (by norm_num) (a z) H.pos (by norm_num)


#print axioms outer
#print axioms broad
#print axioms frame
#print axioms component
#print axioms active
#print axioms empty
#print axioms plan
#print axioms award
#print axioms persistence
#print axioms located
#print axioms joint

end SecondaryRun
end GNRS.Column.Root.Contour
