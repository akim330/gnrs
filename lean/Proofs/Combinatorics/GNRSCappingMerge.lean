import Proofs.Combinatorics.GNRSCappingFar

/-!
# The new ring closes the gap between the two surfaces

The far surface and the ring meet exactly in the far circuit, and
together they are the near surface.
-/

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph List Disc Column Depth Depth.Surface Depth.Surface.System Round Flat Flat.Channel
open Flat.Channel.Fan Steiner Bend Strip Function

universe u
variable {V : Type u} [Fintype V] {E : SimpleGraph V} {M : List V} {T Z W K : Set V}
  {n d c b k room m z δ : ℕ} {a : Active E T Z M n d} {D : Column.Rotation a.P}
  {h : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel c).rim}
  {g : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel b).rim}

omit [Fintype V] in
/-- The vertices of a circuit with two long sides through the points
p, q, r, w and s, t, u, v. -/
theorem rail_nodes {e₁ e₂ e₃ e₄ s₁ s₂ s₃ s₄ t z t' z' : V}
    {P₁ P₂ P₃ P₄ X₂ X₄ B₀ B₁ D₀ D₁ P Q : List V} :
    nodes (Depth.Strip.four e₂ X₂ e₃
      (Row.rail P₃.reverse s₃ (B₁.reverse ++ t' :: (P.reverse ++ t :: D₁)) s₁ P₁) e₁ X₄.reverse e₄
      (Row.rail P₂.reverse s₂ (B₀ ++ z :: (Q ++ z' :: D₀.reverse)) s₄ P₄).reverse) =
    ((nodes (Depth.segment s₁ P₁ e₁) ∪ nodes (Depth.segment s₂ P₂ e₂)) ∪
      (nodes (Depth.segment s₃ P₃ e₃) ∪ nodes (Depth.segment s₄ P₄ e₄))) ∪
    ((nodes (Depth.segment e₂ X₂ e₃) ∪ nodes (Depth.segment e₄ X₄ e₁)) ∪
      (nodes (Depth.segment t P t') ∪ nodes (Depth.segment z Q z'))) ∪
    ((nodes (Depth.segment s₂ B₀ z) ∪ nodes (Depth.segment t' B₁ s₃)) ∪
      (nodes (Depth.segment s₄ D₀ z') ∪ nodes (Depth.segment t D₁ s₁))) := by
  ext v
  simp only [Depth.Strip.four,Row.rail,Depth.segment,Set.mem_union,mem_nodes,List.mem_cons,
    List.mem_append,List.mem_reverse,List.not_mem_nil,or_false]
  grind

namespace Crown
variable {x : Extract a h W K false k room} {s : Fan.Selection x.w x.l m z (x.l+k+1) δ}
  {F : x.Cut m z} (y : Crown x g s F)

/-- The far circuit in twelve arcs. -/
theorem far_nodes : nodes y.far =
    ((nodes (Depth.segment (a.U.start c (x.row.x (s.slot (m+1)))) y.P₁
        (a.U.stop (b-1) (x.row.x (s.slot (m+1))))) ∪
      nodes (Depth.segment (a.U.start c (x.row.x (s.slot (z-1)))) y.P₂
        (a.U.stop (b-1) (x.row.x (s.slot (z-1)))))) ∪
      (nodes (Depth.segment (a.U.start c (x.row.y (s.slot (m+1)))) y.P₃
        (a.U.stop (b-1) (x.row.y (s.slot (m+1))))) ∪
      nodes (Depth.segment (a.U.start c (x.row.y (s.slot (z-1)))) y.P₄
        (a.U.stop (b-1) (x.row.y (s.slot (z-1))))))) ∪
    ((nodes (Depth.segment (a.U.stop (b-1) (x.row.x (s.slot (z-1)))) y.X₂
        (a.U.stop (b-1) (x.row.y (s.slot (m+1))))) ∪
      nodes (Depth.segment (a.U.stop (b-1) (x.row.y (s.slot (z-1)))) y.X₄
        (a.U.stop (b-1) (x.row.x (s.slot (m+1)))))) ∪
      (nodes F.leftPath ∪ nodes F.rightPath)) ∪
    ((nodes (Depth.segment (a.U.start c (x.row.x (s.slot (z-1)))) y.B₀ (x.pin true z)) ∪
      nodes (Depth.segment (x.pin false m) y.B₁ (a.U.start c (x.row.y (s.slot (m+1)))))) ∪
      (nodes (Depth.segment (a.U.start c (x.row.y (s.slot (z-1)))) y.D₀ (x.pin false z)) ∪
      nodes (Depth.segment (x.pin true m) y.D₁ (a.U.start c (x.row.x (s.slot (m+1))))))) := by
  rw [y.far_bare.vertices]
  exact rail_nodes

/-- On row c the middle piece adds only the outer sides of the two
sectors at its ends. -/
theorem middle_rim {v : V} (p : v ∈ F.B) (r : v ∈ nodes (a.U.wheel c).rim) :
    v ∈ nodes y.far ∨ v ∈ y.top.sheet.face ∨ v ∈ y.low.sheet.face := by
  have t := y.top_middle.symm.subset
  have l := y.low_middle.symm.subset
  rw [y.far_nodes]
  rcases middle_seams.subset ⟨p,r⟩ with q | q
  · rw [y.upper] at q
    by_cases q' : v ∈ nodes (Depth.segment (a.U.start c (x.row.x (s.slot (m+1)))) y.A
        (a.U.start c (x.row.x (s.slot (z-1)))))
    · exact .inr (.inl (t q').1)
    refine .inl (.inr ?_)
    simp [Depth.segment] at q q' ⊢
    tauto
  rw [back_segment,y.lower] at q
  by_cases q' : v ∈ nodes (Depth.segment (a.U.start c (x.row.y (s.slot (m+1)))) y.C
      (a.U.start c (x.row.y (s.slot (z-1)))))
  · exact .inr (.inr (l q').1)
  refine .inl (.inr ?_)
  simp [Depth.segment] at q q' ⊢
  tauto

/-- On row c the outer pieces lie in the two gaps. -/
theorem outer_rim {v : V} (p : v ∈ F.A ∨ v ∈ F.C) (r : v ∈ nodes (a.U.wheel c).rim) :
    v ∈ y.gap.sheet.face ∨ v ∈ y.gap'.sheet.face := by
  rcases p with p | p
  · rcases left_seams.subset ⟨p,r⟩ with q | q
    · exact .inr (y.gap'_left.symm.subset q).1
    rw [back_segment] at q
    exact .inl (y.gap_left.symm.subset q).1
  rcases right_seams.subset ⟨p,r⟩ with q | q
  · exact .inl (y.gap_right.symm.subset q).1
  exact .inr (y.gap'_right.symm.subset q).1

/-- A sector of the strip meets a gap only in the far circuit. -/
theorem sector_gap {v : V} (p : v ∈ y.top.sheet.face ∨ v ∈ y.low.sheet.face)
    (q : v ∈ y.gap.sheet.face ∨ v ∈ y.gap'.sheet.face) : v ∈ nodes y.far := by
  rw [y.far_nodes]
  rcases p with p | p <;> rcases q with q | q
  · exact .inl (.inl (.inl (.inr (y.sectors.meet.subset ⟨p,q⟩))))
  · exact .inl (.inl (.inl (.inl (y.sectors.roll.roll.roll.meet.subset ⟨q,p⟩))))
  · exact .inl (.inl (.inr (.inl (y.sectors.roll.meet.subset ⟨q,p⟩))))
  exact .inl (.inl (.inr (.inr (y.sectors.roll.roll.meet.subset ⟨p,q⟩))))

theorem strip_ring {v : V} (p : v ∈ y.stripSet) (q : v ∈ y.ringSet) : v ∈ nodes y.far := by
  have side {v : V} (p : v ∈ y.top.sheet.face ∨ v ∈ y.low.sheet.face) (q : v ∈ y.ringSet) :
      v ∈ nodes y.far := by
    have core : v ∈ h.core := p.elim (fun p => face_core _ y.sectors.split p)
      (fun p => face_core _ y.sectors.roll.roll.split p)
    refine y.sector_gap p ?_
    rcases q with ((q | q) | q) | q
    · exact .inl q
    · exact y.outer_rim (.inl q) (face_strip (x := x) Set.Subset.rfl ⟨core,F.left_sub q⟩)
    · exact .inr q
    exact y.outer_rim (.inr q) (face_strip (x := x) Set.Subset.rfl ⟨core,F.right_sub q⟩)
  rcases p with (p | p) | p
  · exact side (.inl p) q
  · have near (core : v ∈ h.core) : v ∈ nodes y.far :=
      (y.middle_rim p (face_strip (x := x) Set.Subset.rfl ⟨core,F.middle_sub p⟩)).elim id
        (fun r => side r q)
    rcases q with ((q' | q') | q') | q'
    · exact near (face_core _ y.sectors.roll.split q')
    · rw [y.far_nodes]
      exact .inl (.inr (.inr (.inl (F.one.subset ⟨q',p⟩))))
    · exact near (face_core _ y.sectors.roll.roll.roll.split q')
    rw [y.far_nodes]
    exact .inl (.inr (.inr (.inr (F.two.subset ⟨p,q'⟩))))
  exact side (.inr p) q

theorem core_ring (u : a.Cuts D) (o : Oriented a.U c h) (v : Oriented a.U b g) (hc : 1 ≤ c)
    (cb : c < b) (bd : b ≤ d) {w : V} (p : w ∈ g.core) (q : w ∈ y.ringSet) :
    w ∈ nodes y.far := by
  have e := y.gap.bottom_meet y.sectors.roll.split
  have e' := y.gap'.bottom_meet y.sectors.roll.roll.roll.split
  rw [g.sheet_core] at e e'
  have r := v.strict u.nest o hc cb bd p
  have off (t : w ∈ x.rung.T) : False :=
    r.2 (face_strip (F' := h.core) (x := x) Set.Subset.rfl ⟨r.1,t⟩)
  rw [y.far_nodes]
  rcases q with ((q | q) | q) | q
  · exact .inl (.inr (.inl (.inl (e.subset ⟨q,p⟩))))
  · exact (off (F.left_sub q)).elim
  · exact .inl (.inr (.inl (.inr (e'.subset ⟨q,p⟩))))
  exact (off (F.right_sub q)).elim

/-- The area of the near surface. -/
theorem area (u : a.Cuts D) (o : Oriented a.U c h) (v : Oriented a.U b g) (hc : 1 ≤ c)
    (cb : c < b) (bd : b ≤ d) (S : Set V) :
    S ∪ h.core ∪ x.rung.T = (S ∪ g.core ∪ y.stripSet) ∪ y.ringSet := by
  have sep : Disjoint (nodes (a.U.wheel c).rim) (nodes (a.U.wheel b).rim) :=
    a.U.apart _ (by omega) _ bd (by omega)
  have un := y.sectors.four_cover.union y.sectors.split sep
  apply Set.Subset.antisymm
  · rintro w ((p | p) | p)
    · exact .inl (.inl (.inl p))
    · by_cases q : w ∈ g.core
      · exact .inl (.inl (.inr q))
      have r : w ∈ (h.sheet a.robust).zone (g.sheet a.robust) := by
        refine ⟨by rwa [h.sheet_core],fun r => q ?_⟩
        rw [← g.sheet_core a.robust]
        exact r.1
      rw [← un] at r
      rcases r with (r | r) | (r | r)
      · exact .inl (.inr (.inl (.inl r)))
      · exact .inr (.inl (.inl (.inl r)))
      · exact .inl (.inr (.inr r))
      exact .inr (.inl (.inr r))
    rw [← F.cover] at p
    rcases p with (p | p) | p
    · exact .inr (.inl (.inl (.inr p)))
    · exact .inl (.inr (.inl (.inr p)))
    exact .inr (.inr p)
  rintro w (((p | p) | (p | p) | p) | ((p | p) | p) | p)
  · exact .inl (.inl p)
  · exact .inl (.inr (v.strict u.nest o hc cb bd p).1)
  · exact .inl (.inr (face_core _ y.sectors.split p))
  · exact .inr (F.middle_sub p)
  · exact .inl (.inr (face_core _ y.sectors.roll.roll.split p))
  · exact .inl (.inr (face_core _ y.sectors.roll.split p))
  · exact .inr (F.left_sub p)
  · exact .inl (.inr (face_core _ y.sectors.roll.roll.roll.split p))
  exact .inr (F.right_sub p)

end Crown

#print axioms Crown.far_nodes
#print axioms Crown.strip_ring
#print axioms Crown.core_ring
#print axioms Crown.area
end GNRS.Tiles
