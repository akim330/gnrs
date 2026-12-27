import Proofs.Combinatorics.GNRSColumnGeometryClips

/-!
# Packing and coins for all secondary clips

At any representative, all incident groups share the old ordinary
comparison chart of that point. Thus every admitted seed in those
groups can be tested with one fixed field. This realizes the witnesses
for the packing and persistence theorems without a global choice of a
single old chart. The argument also applies after arbitrary thinning.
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
  {z : S.Point}

namespace Active
variable (b : H.Active S σ) (c : H.Component S)

/-- Turn each actual pair into a surviving-seed witness. Its partner
need not be admitted and need not be in the component of the seed. -/
theorem witness (P : T.Old) (eq : P.field = (oldAt A b.1.center).raw ∘ Region.point)
    (w : S.Point) (hw : w ∈ (b.clip c).F.points) :
    ∃ a, Region.Seed P J r (Region.broaden T H.sub w) a := by
  obtain ⟨x,h,rfl,_,_⟩ := hw
  have same : oldAt A x = oldAt A b.1.center := congrArg A.model (h.same 0)
  rw [← same] at eq
  exact ⟨_,h.1.witness.choose_spec.seed H.short P eq⟩

/-- All seeds of this proposal are padded for the center's layer. -/
theorem padded (w : S.Point) (hw : w ∈ (b.clip c).F.points) :
    T.padded (H.layer (.inl b.1.center)) (r/10^14) (r/10^14/50) w.col := by
  obtain ⟨x,h,rfl,_,_⟩ := hw
  rw [← h.layer]
  exact h.1.padded

/-- A second seed in the first cell would force the two column sets
to agree by the half-open tiling convention. -/
theorem distinct (d : H.Active S σ) (ne : b ≠ d)
    (w : S.Point) (hw : w ∈ (b.clip c).F.points)
    (a : S.Point) (ha : a ∈ (d.clip c).F.points) :
    a.col ∉ T.cell (H.layer (.inl b.1.center)) (r/10^14) w.col := by
  obtain ⟨x,h,rfl,_,_⟩ := hw
  obtain ⟨y,k,rfl,_,_⟩ := ha
  rw [← h.layer]
  intro mem
  exact ne (Subtype.ext (Subtype.ext (h.2.symm.trans ((key_eq mem).symm.trans k.2))))

end Active

namespace Component
variable (c : H.Component S)
include c


/-- One old profile for all groups reaching z. If there are none,
the field is irrelevant and a zero cap suffices. -/
theorem common (σ : Bool) (here : S.Here z.col) :
    ∃ P : T.Old, ∀ b : H.Active S σ, (b.clip c).domain z →
      P.field = (oldAt A b.1.center).raw ∘ Region.point := by
  by_cases some : ∃ b : H.Active S σ, (b.clip c).domain z
  · obtain ⟨b,hb⟩ := some
    have pair := b.1.chosen.1.witness.choose_spec
    obtain ⟨P,eq⟩ := pair.exists_old (by linarith only [H.width,H.pos]) (H.caps _)
    refine ⟨P,fun d hd => ?_⟩
    have same : oldAt A d.1.center = oldAt A b.1.center :=
      congrArg A.model ((d.names c z here hd 0).1.symm.trans (b.names c z here hb 0).1)
    rw [same]
    exact eq
  exact ⟨⟨I,H.closed,Set.Subset.rfl,T.u,T.m,0,le_rfl,(H.pos.trans H.room).le⟩,
    fun b hb => (some ⟨b,hb⟩).elim⟩

/-- Packing witnesses for any subfamily that uses each group at
most once, including both the full and the kept families. -/
theorem surviving {X : Type*} (family : X → H.Active S σ) (inj : Function.Injective family)
    (here : S.Here z.col) :
    ∃ P : T.Old, Nonempty (Region.SecondaryClip.Surviving P H.sub
      (fun b => (family b).clip c) z) := by
  obtain ⟨P,eq⟩ := c.common σ here
  exact ⟨P,⟨{
    layer := fun b => H.layer (.inl (family b).1.center)
    witness := fun b hb => (family b).witness c P (eq (family b) hb)
    padded := fun b _ => (family b).padded c
    distinct := fun b d _ _ ne => (family b).distinct c (family d) (fun h => ne (inj h))
  }⟩⟩

/-- Bound the number of incident groups before drawing any group
coins, uniformly in the number of vertices. -/
theorem count (σ : Bool) (here : S.Here z.col) :
    Fintype.card {b : H.Active S σ // (b.clip c).domain z} ≤ 1600000002 := by
  obtain ⟨P,⟨L⟩⟩ := c.surviving (fun b : H.Active S σ => b) Function.injective_id here
  exact L.count c.wide H.closed' here H.pos (by linarith only [H.width,H.pos]) H.room


/-- Coin coordinates read by this component at the given point.
The broad cell itself is the coordinate, also on other components. -/
def incident (σ : Bool) (z : S.Point) : Finset (Set R.Index) :=
  Finset.univ.image (fun b : {b : H.Active S σ // (b.clip c).domain z} => b.1.1.1)

theorem incident_card (σ : Bool) (here : S.Here z.col) :
    (c.incident σ z).card ≤ 1600000002 := by
  unfold incident
  exact Finset.card_image_le.trans (by rw [Finset.card_univ]; exact c.count σ here)

theorem incident_mem (b : H.Active S σ) (dom : (b.clip c).domain z) :
    b.1.1 ∈ c.incident σ z :=
  Finset.mem_image.mpr ⟨⟨b,dom⟩,Finset.mem_univ _,rfl⟩

/-- A prescription retaining only a particular coordinate excludes all
proposals at a far partner. This also covers a different broad component
or a different narrow one. -/
theorem isolated (σ : Bool) (hx : (point R x).2 ∈ I) (hy : (point R y).2 ∈ J)
    (here : S.Here (.inl y)) (far : r ≤ distance G l x y)
    (chosen : Set R.Index) (mem : Sum.inl x ∈ chosen)
    (coins : Set R.Index → Bool)
    (off : ∀ i ∈ c.incident σ (vertex S y hy), coins i = true → i = chosen)
    (b : H.Active S σ) (kept : coins b.1.1 = true) :
    ¬ (b.clip c).domain (vertex S y hy) := by
  intro dom
  have eq := off _ (c.incident_mem b dom) kept
  exact b.outside c hx (eq.symm ▸ mem) hy here far dom

end Component

/-- An admitted vertex's group is among its incident coins. -/
lemma Suitable.incident (h : H.Suitable x) (c : H.Component S) (here : S.Here (.inl x))
    (accepted : (oldAt B x).Accepts h.group.raw r (vertex S x h.first) σ) :
    H.key x ∈ c.incident σ (vertex S x h.first) :=
  c.incident_mem (h.active here accepted) (h.domain c here accepted)


#print axioms Active.witness
#print axioms Active.padded
#print axioms Active.distinct
#print axioms Component.common
#print axioms Component.surviving
#print axioms Component.count
#print axioms Component.incident_card
#print axioms Component.incident_mem
#print axioms Component.isolated
#print axioms Suitable.incident

end GNRS.Column.Root.Contour.Secondary
