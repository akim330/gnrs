import Proofs.Combinatorics.GNRSColumnChartSecondary
import Proofs.Combinatorics.GNRSColumnSeparationSeeds

/-!
# Whole-ball persistence for the secondary maximum

For each domain containing the center choose the admitted seed closest
to it. These are actual narrow-band paths to witnesses from distinct
padded groups of the broad band. Apply the checked packing theorem to
these representatives. Domains meeting only part of the ball have
already been excluded by the exact sphere test, before comparing any
of the random inputs.
-/

noncomputable section
open scoped Classical
namespace GNRS.Column.Root.Contour.Region
open SimpleGraph Interpolation Separation Competition

variable {V I X W B : Type*} {G : SimpleGraph V} {l : V → V → ℝ} {o : V}
  {R : Root G l o} {D : R.Contour} {J K : Set ℝ} {S : Region D J} {T : Region D K}
  {r κ ρ : ℝ} {m : ℕ}

/-- The same representative viewed in a larger band. -/
def broaden (T : Region D K) (sub : J ⊆ K) (y : S.Point) : T.Point :=
  ⟨y.col,y.ht,sub y.mem⟩

namespace SecondaryClip
variable [Fintype V]

/-- A surviving seed in a group contributing at x. Test only those
groups where the old broad-band chart must be common. In particular
unrelated faraway groups do not have to use this chart. -/
structure Surviving (P : T.Old) (sub : J ⊆ K) (groups : B → SecondaryClip S r)
    (x : S.Point) where
  layer : B → ℝ
  witness : ∀ b, (groups b).domain x → ∀ w ∈ (groups b).F.points,
    ∃ y, Seed P J r (broaden T sub w) y
  padded : ∀ b, (groups b).domain x → ∀ w ∈ (groups b).F.points,
    T.padded (layer b) (r/10^14) (r/10^14/50) w.col
  distinct : ∀ b c, (groups b).domain x → (groups c).domain x → b ≠ c →
    ∀ u ∈ (groups b).F.points, ∀ v ∈ (groups c).F.points,
      v.col ∉ T.cell (layer b) (r/10^14) u.col

namespace Surviving
variable {P : T.Old} {sub : J ⊆ K} {groups : B → SecondaryClip S r} {x : S.Point}
  (L : Surviving P sub groups x)

/-- Every component with an active domain at x supplies its own
nearest seed and a path in the narrow band of length at most R. -/
def select (wide : S.Wide) (closed : IsClosed J) (here : S.Here x.col) (hr : 0 < r) :
    Selection P J r (broaden T sub x) {b // (groups b).domain x} where
  x b := broaden T sub ((groups b.1).F.closest x)
  y b := (L.witness b.1 b.2 _ ((groups b.1).F.member x)).choose
  test b := (L.witness b.1 b.2 _ ((groups b.1).F.member x)).choose_spec
  layer b := L.layer b.1
  interior b := L.padded b.1 b.2 _ ((groups b.1).F.member x)
  distinct b c ne := L.distinct b.1 c.1 b.2 c.2 (fun h => ne (Subtype.ext h))
    _ ((groups b.1).F.member x) _ ((groups c.1).F.member x)
  nearby b := by
    let F := (groups b.1).F
    have bound : F.gap x ≤ r/10^8 := b.2
    exact ⟨F.gap x, by linarith only [hr,bound],
      wide.shortest closed x _ here (F.here _ (F.member x))⟩

include L in
theorem count [Fintype B] (wide : S.Wide) (closed : IsClosed J) (here : S.Here x.col)
    (hr : 0 < r) (thin : T.a ≤ r/10^20) (room : r < T.B) :
    Fintype.card {b // (groups b).domain x} ≤ 1600000002 :=
  (L.select wide closed here hr).bound hr thin room sub

end Surviving

variable [Fintype B] [Fintype I] [DecidableEq I]
  {x : X} {view : X → S.Point}

/-- Conditional estimate in physical length units, independent of
the graph, the number of current groups, and the old chart history.
The maximum may come from an arbitrary tie rule respecting inheritance. -/
theorem persistence (vis : Views S view x ρ) (wide : S.Wide)
    (convex : Set.OrdConnected J) (closed : IsClosed J) (hr : 0 < r)
    (width : 10^6*S.a ≤ 1/10*(r/10^11/8)) (hk : 0 < κ) (tiny : κ ≤ 1/10^6)
    (rad : ρ ≤ r/10^58) (low : ℝ) (groups : B → SecondaryClip S r)
    (hm : 0 < m) (draw : ∀ b, SecondarySlots (groups b).A I W m)
    (disj : ∀ b c, b ≠ c → Disjoint (draw b).used (draw c).used)
    {P : T.Old} {sub : J ⊆ K} (survive : Surviving P sub groups (view x))
    (thin : T.a ≤ r/10^20) (room : r < T.B)
    (safe : ∀ b, (groups b).Boundary)
    (old : X → ℝ) (tag : W) (oldVar : ∀ y, |old y - old x| ≤ 5*ρ)
    (agree : ∀ b y, (groups b).domain (view y) → (groups b).old (view y) = old y)
    (lip : ∀ b y, (groups b).domain (view y) → ∀ w ∈ ball (view x) ρ,
      (groups b).domain w → (groups b).old w - (groups b).old (view y) ≤ 10*ρ)
    (ordered : ∀ b, (groups b).ordinary = true → (groups b).domain (view x) →
      ∀ y, (groups b).domain (view y) →
        |(groups b).L (view y) - (groups b).L (view x)| ≤ ρ)
    (out : Competition.Field I X W m)
    (h : ∀ a y, Maximum (old y,tag) (fun b => (groups b).domain (view y))
      (fun b => (groups b).offer hm (draw b) κ low a (view y)) (out a y)) :
    mass Separation.uniform (fun a => ∃ y, (out a x).2 ≠ (out a y).2) ≤
      ((1600000002 : ℝ) * (6*(generations (1/10)+1)+2 : ℕ) + 1)^2 *
        (4*(ρ/κ) + r/m) / (r/10^56) := by
  let dom := fun b y => (groups b).domain (view y)
  let input := fun b a y => (groups b).offer hm (draw b) κ low a (view y)
  have pos : 0 ≤ ρ := dist_nonneg.trans (vis.within x)
  have off : Inactive dom input old := by
    rintro b y hy ⟨z,hz⟩ a
    rw [← agree b y hy]
    exact (groups b).crossing hm (draw b) vis convex hr rad (safe b) κ low y z hy hz
      (lip b y hy) a
  have size : Fintype.card (Full dom) ≤ 1600000002 := by
    let inclusion : Full dom → {b // (groups b).domain (view x)} := fun b => ⟨b.1,b.2 x⟩
    refine (Fintype.card_le_of_injective inclusion ?_).trans
      (survive.count wide closed vis.here hr thin room)
    exact fun _ _ e => Subtype.ext (congrArg (fun b : {b // (groups b).domain (view x)} => b.val) e)
  simpa only [Nat.cast_ofNat] using
    persist (support := fun b => (draw b).used) (dom := dom) (input := input)
      (out := out) h off (fun y => (oldVar y).trans (slope_room hk tiny pos))
      (fun b c ne => disj _ _ (fun e => ne (Subtype.ext e)))
      (fun b => (groups b.1).listed hm (draw b.1) vis hr width hk tiny rad low
        (fun ordinary y => ordered b.1 ordinary (b.2 x) y (b.2 y)))
      size (by positivity) (by positivity) (by positivity)

#print axioms Surviving.select
#print axioms Surviving.count
#print axioms persistence
end SecondaryClip
end GNRS.Column.Root.Contour.Region
