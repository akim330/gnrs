module

public import Proofs.Combinatorics.GNRSCappingEdges
public import Proofs.Combinatorics.GNRSCappingMiss
public import Proofs.Combinatorics.GNRSGluingReturn

/-!
# The new cell of a crosscap

Return the new ring to the vertices left inside row c. The surface then
consists of the disk beyond row b and of the long strip, and it has one
opening. The new cell and its graph form a genuine system.
-/

@[expose] public section

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph List Disc Column Depth Depth.Surface Depth.Surface.System Round Flat Flat.Channel
open Flat.Channel.Fan Steiner Bend Strip Function

universe u
variable {V : Type u} [Fintype V] {G H : SimpleGraph V} {S Z W K : Set V} {q m₀ t : ℕ} {i : Fin q}
  {f : Fin q → List V} {cell : Fin q → Set V} {net : Fin q → SimpleGraph V}
  {A : Surface S (Set.range f) m₀} {n d c b k room m z δ : ℕ}
  {a : Active (net i) (cell i) Z (f i) n d} {D : Column.Rotation a.P}
  {h : Halo (internal (net i) (cell i)) Z a.K (nodes a.L) D (a.U.wheel c).rim}
  {g : Halo (internal (net i) (cell i)) Z a.K (nodes a.L) D (a.U.wheel b).rim}

namespace Crown
variable {x : Extract a h W K false k room} {s : Fan.Selection x.w x.l m z (x.l+k+1) δ}
  {F : x.Cut m z} (y : Crown x g s F)

theorem ring_sub : y.ringSet ⊆ K := by
  rintro v (((p|p)|p)|p)
  · exact x.core (face_core _ y.sectors.roll.split p)
  · exact (x.rung.sub (F.left_sub p)).1
  · exact x.core (face_core _ y.sectors.roll.roll.roll.split p)
  exact (x.rung.sub (F.right_sub p)).1

/-- The ring belongs to the compressed cell. -/
theorem ring_pressed (r : Ring y.ringGraph y.ringSet x.near y.far) (fr : x.Framed) (hc : 1 ≤ c)
    (cb : c < b) (bd : b ≤ d) (hk : 2 ≤ k) {p r' : V} (e : y.ringGraph.Adj p r') :
    (pressed (net i) (cell i) W K).Adj p r' := by
  have hp := y.ring_sub (r.ends e)
  have hr := y.ring_sub (r.ends e.symm)
  rcases y.ring_edge fr hc cb bd hk e with e | e
  · have e' : a.P.Adj p r' := by
      rcases (h.sheet_adj a.robust).mp e with e | e
      · exact e.1
      exact e.elim (fun e => h.cycle.edge e) fun e => (h.cycle.edge e).symm
    exact x.trim.edge hp hr (a.real e').1
  exact a.inner_le h e

theorem installed (fr : x.Framed) (u : a.Cuts D) (o : Oriented a.U c h) (v : Oriented a.U b g)
    (ok : Narrow G (net i) (cell i) Z) (hc : 1 ≤ c) (cb : c < b) (bd : b < d) (hk : 2 ≤ k)
    (base : Base t G S Z A cell net i W K H)
    (ring : Ring y.ringGraph y.ringSet x.near y.far)
    (two : Biconnected y.ringGraph y.ringSet) :
    ∃ Q : Surface (S ∪ g.core ∪ y.stripSet)
        (Set.range (revise {i} f (fun _ : Fin 1 => y.far))) (m₀+1),
      Surface.System H (Z ∪ W) Q (revise {i} cell (fun _ : Fin 1 => y.left ∪ y.ringSet))
        (revise {i} net (fun _ : Fin 1 =>
          internal (internal x.net y.left) y.left ⊔ y.ringGraph)) ∧
      Faithful H (Z ∪ W) (revise {i} cell (fun _ : Fin 1 => y.left ∪ y.ringSet))
        (revise {i} net (fun _ : Fin 1 =>
          internal (internal x.net y.left) y.left ⊔ y.ringGraph)) ∧
      Supported H (unionCells (S ∪ g.core ∪ y.stripSet)
        (revise {i} cell (fun _ : Fin 1 => y.left ∪ y.ringSet)) ∪ (Z ∪ W)) ∧
      y.left ∩ y.ringSet = nodes x.near ∧ Disjoint y.ringSet (Z ∪ W) := by
  have cd : c < d := by omega
  have deep : g.core ⊆ K := fun p m => x.core (v.strict u.nest o hc cb bd.le m).1
  obtain ⟨Q₁,sys₁,ok₁,sup₁,ed₁⟩ := x.near_system u ok hc cd hk base
  obtain ⟨Q₂,sys₂,-,-,ed₂⟩ := slide_row u x.trim ok (by omega) bd g deep base
  have old {p : V} (hS : p ∈ S) (hK : p ∈ K) : p ∈ g.core := by
    have r := (base.sys.meet i).subset ⟨hS,by rwa [update_self]⟩
    exact (u.pressed_collar x.trim ok (by omega) bd g deep).ring.inside r
  have off : ∀ p r, Rim (others f i) p r → p ∉ y.stripSet := fun p r e m =>
    (base.sys.window i).off p r e (by rw [update_self]; exact y.strip_sub x.core m)
  obtain ⟨per,Q,ed⟩ := y.far_surface Q₂ sys₂.orders u o v hc cb bd.le
    (fun p m => old m.1 (y.strip_sub x.core m.2)) off
  -- Every edge of the ring is real, so the ring avoids the deleted vertices.
  have real {p r : V} (e : y.ringGraph.Adj p r) : H.Adj p r ∧ p ∉ Z ∪ W ∧ r ∉ Z ∪ W := by
    have e' := y.ring_pressed ring fr hc cb bd.le hk e
    exact base.faith i p (by rw [update_self]; exact e'.2.1) r
      (by rw [update_self]; exact e'.2.2) (by rwa [update_self])
  have clean : Disjoint y.ringSet (Z ∪ W) := by
    rw [Set.disjoint_left]
    intro p hp bad
    have nb : x.rung.box.b ∈ nodes x.near := by simp [Extract.near,Depth.Strip.two]
    have nz : x.pin true z ∈ nodes y.far := by simp [Depth.Strip.two]
    have hb := ring.inside nb
    have hz := ring.swap.inside nz
    have ne : x.rung.box.b ≠ x.pin true z :=
      fun e => Set.disjoint_left.mp ring.separate.apart nb (e ▸ nz)
    have : Nontrivial y.ringSet := ⟨⟨_,hb⟩,⟨_,hz⟩,fun e => ne (congrArg Subtype.val e)⟩
    obtain ⟨r,e⟩ := two.1.preconnected.exists_adj_of_nontrivial ⟨p,hp⟩
    exact (real (r := r) e).2.1 bad
  have meet : (S ∪ g.core ∪ y.stripSet) ∩ y.ringSet = nodes y.far := by
    apply Set.Subset.antisymm
    · rintro p ⟨(p | p) | p,r⟩
      · exact y.core_ring u o v hc cb bd.le (old p (y.ring_sub r)) r
      · exact y.core_ring u o v hc cb bd.le p r
      exact y.strip_ring p r
    have hit : y.far ∈ Set.range (revise {i} f (fun _ : Fin 1 => y.far)) :=
      ⟨Retreat.placed {i} 0,Retreat.value 0⟩
    exact Set.subset_inter (Strip.listed Q hit (by simp [Depth.Strip.two]; omega)) ring.swap.inside
  have got := return_one (y.area u o v hc cb bd.le S) per ring meet (D := Q) (B := Q₁)
    (fun p r e => by
      rw [ed,ed₂]
      rcases (ed₁ p r).mp e with (e | e) | e
      · exact .inl (.inl (.inl e))
      · exact (y.near_edges fr hc cb bd.le hk (.inl e)).imp_left
          fun e => e.imp_left .inr
      exact (y.near_edges fr hc cb bd.le hk (.inr e)).imp_left fun e => e.imp_left .inr)
    sys₁ ok₁ sup₁ clean (fun p r e => (real e).1)
  exact ⟨Q,got.1,got.2.1,got.2.2.1,got.2.2.2,clean⟩

end Crown
end GNRS.Tiles
