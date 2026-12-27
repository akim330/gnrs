module

public import Proofs.Combinatorics.GNRSCappingPattern
public import Proofs.Combinatorics.GNRSSurgeryShapeStages

/-!
# The capping stage

A crosscap strip is divided into a middle piece with many bars and two
outer pieces. The middle piece is added to the surface. The outer pieces
and two sectors of an annulus of the parent form the ring of the new
cell. The new channel uses the unused columns between the two ends of
the strip, and the middle bars are recorded as a crosscap.
-/

@[expose] public section

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph List Disc Column Depth Depth.Surface Round Flat Flat.Channel
open Flat.Channel.Fan Steiner Bend Strip Function

universe u

/-- S2 and S3 for a crosscap. -/
theorem capping (t κ s : ℕ) : Capping.{u} t κ s := by
  intro n' d'
  -- δ rows and width columns for the new channel.
  let δ := max d' 1
  let width := max n' 4
  refine ⟨2*δ+κ+10+2,width+1,2,δ+3,?_⟩
  intro V _ G H S Z W K q m₀ f cell net A i n d c e w a D h _ small st x₀
  have pos : 1 ≤ δ := le_max_right _ _
  have hw : 4 ≤ width := le_max_right _ _
  have hc := st.low
  have high := st.high
  have spare := st.spare
  have u := st.cuts
  have o := st.first
  have base := st.base
  have ok : Narrow G (net i) (cell i) Z := st.site.faith i
  obtain ⟨x,fr,-⟩ := x₀.inner
  let r := x.l+(2*δ+κ+10)+1
  have last := x.last
  have σ : Fan.Selection x.w x.l (x.l+δ+2) (r-δ-2) r δ :=
    Selection.choose (by omega) (by omega)
  obtain ⟨F⟩ := x.rung.ladder.divide (i := x.l+δ+2) (j := r-δ-2) (by omega) (by omega) (by omega)
  -- The patterns are read one row earlier, which leaves a spare row.
  obtain ⟨g,v⟩ := u.nest.orient (c+δ+1) (by omega) (by omega)
  obtain ⟨l,z⟩ := u.nest.orient (e-1) (by omega) (by omega)
  obtain ⟨y⟩ := x.crown u o v hc (by omega) (by omega) (by omega) σ F
  let l₀ := offset x.o (x.row.x (σ.slot r))+1
  have lo : offset x.o (x.row.x (σ.slot r)) < l₀ := Nat.lt_succ_self _
  have hi : l₀+width ≤ offset x.o (x.row.y (σ.slot x.l)) := by
    have := x.wide.inner (σ.slot r) (σ.slot x.l)
    have h (p : Fin n) : x.o.val ≤ clock x.o p := by unfold clock; split <;> omega
    have := h (x.row.x (σ.slot r))
    have := h (x.row.y (σ.slot x.l))
    unfold l₀ offset
    omega
  obtain ⟨ring,two,C,cross,start,stop,mid,blocks,rims⟩ :=
    y.ring u o v hc (by omega) (by omega) pos hw lo hi
  obtain ⟨Q,sys,faith,supp,eq,clean⟩ := y.installed fr u o v ok (by omega) (by omega)
    (by omega) (by omega) base ring two
  have cell_sub : y.left ∪ y.ringSet ⊆ K := Set.union_subset
    ((y.left_sub (by omega) (by omega) (by omega)).trans Set.inter_subset_left) y.ring_sub
  let act := Active.install (internal x.net y.left) ring two cross eq clean
  have edges : internal (internal (internal x.net y.left) y.left ⊔ y.ringGraph)
      (y.left ∪ y.ringSet) ≤ pressed (net i) (cell i) W K := by
    intro p q e
    rcases e.1 with e | e
    · exact a.inner_le h e.1.1
    exact y.ring_pressed ring fr (by omega) (by omega) (by omega) (by omega) e
  have inside := y.inside (N := internal x.net y.left) (l := l) ring two cross eq clean u o v z
    (by omega) pos (by omega) (by omega) (by omega) (by omega) edges y.ring_sub lo hi
    start stop mid blocks rims
  have pattern := y.pattern (κ := κ) (l := l) u o v z ok (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) cell_sub lo hi
  have more : S ⊆ S ∪ g.core ∪ y.stripSet := fun _ p => .inl (.inl p)
  refine ⟨m₀+1,.inl rfl,{
    H := H
    S' := S ∪ g.core ∪ y.stripSet
    W := W
    K := K
    F := pressed (net i) (cell i) W K
    press := x.trim.press
    r := fun _ => y.far
    block := fun _ => y.left ∪ y.ringSet
    fresh := fun _ => internal (internal x.net y.left) y.left ⊔ y.ringGraph
    surf := Q
    cols := fun _ => width
    deep := fun _ => δ
    act := fun _ => act
    old := more
    small := small
    wide := fun _ => le_max_left _ _
    depth := fun _ => le_max_left _ _
    clean := by
      rw [Set.union_assoc,Set.disjoint_union_left]
      exact ⟨base.clean,y.added_clean fr u o v (by omega) (by omega) (by omega)⟩
    sys := sys
    faith := faith
    supp := supp
    no := base.no
    back := fun _ _ _ _ le p => base.back le (p.restrict more) },
    pick x.o l₀,c,e-1,D,l,by omega,u,z,inside,pattern⟩
end GNRS.Tiles
