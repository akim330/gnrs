import Proofs.Combinatorics.GNRSCappingMerge

/-!
# Edges of the ring around a crosscap strip

Every edge drawn on the near surface is drawn on the far surface or in
the ring. Every edge of the ring belongs to the compressed cell.
-/

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph List Disc Column Depth Depth.Surface Depth.Surface.System Round Flat Flat.Channel
open Flat.Channel.Fan Steiner Bend Strip Function

universe u
variable {V : Type u} [Fintype V] {G E : SimpleGraph V} {M : List V} {T Z W K : Set V}
  {n d c b k room m z δ : ℕ} {a : Active E T Z M n d} {D : Column.Rotation a.P}
  {h : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel c).rim}
  {g : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel b).rim}

omit [Fintype V] in
theorem step_back {p q v w : V} {L : List V} (t : Step (Depth.segment p L q) v w) :
    Step (Depth.segment q L.reverse p) w v := by
  rw [← Depth.Strip.reverse]
  exact t.reverse

/-- An edge of row c is an edge of the closed part beyond it. -/
theorem Halo.rim_edge {v w : V} (r : Disc.Next (a.U.wheel c).rim v w) :
    (h.sheet a.robust).graph.Adj v w := (h.sheet_adj a.robust).mpr (.inr (.inl r))

namespace Extract
variable (x : Extract a h W K false k room)

theorem upper_edge (hc : 1 ≤ c) (cd : c < d) (hk : 2 ≤ k) {v w : V}
    (t : Step (Depth.segment x.rung.box.a x.rung.box.U x.rung.box.b) v w) :
    (h.sheet a.robust).graph.Adj v w := by
  have rot := x.straight hc cd hk
  exact Halo.rim_edge (((four_steps (rot.nodup_iff.mp (a.U.wheel c).neat)).mpr
    (.inl (.inl t))).rotate rot.symm)

theorem lower_edge (hc : 1 ≤ c) (cd : c < d) (hk : 2 ≤ k) {v w : V}
    (t : Step (Depth.segment x.rung.box.c x.rung.box.O x.rung.box.r) v w) :
    (h.sheet a.robust).graph.Adj v w := by
  have rot := x.straight hc cd hk
  exact (Halo.rim_edge (((four_steps (rot.nodup_iff.mp (a.U.wheel c).neat)).mpr
    (.inl (.inr (step_back t)))).rotate rot.symm)).symm

/-- An edge of the whole strip lies on row c or in the compressed graph. -/
theorem whole_edge (fr : x.Framed) (hc : 1 ≤ c) (cd : c < d) (hk : 2 ≤ k) {v w : V}
    (e : x.whole.Adj v w) : (h.sheet a.robust).graph.Adj v w ∨
      v ∈ x.rung.T ∧ w ∈ x.rung.T ∧ x.net.Adj v w := by
  obtain ⟨_,p⟩ := x.rung.ladder.patch
  have nd : (Depth.Strip.four x.rung.box.a x.rung.box.U x.rung.box.b x.rung.X
    x.rung.box.c x.rung.box.O x.rung.box.r x.rung.Y).Nodup := p.nd
  have inside : nodes (Depth.Strip.four x.rung.box.a x.rung.box.U x.rung.box.b x.rung.X
    x.rung.box.c x.rung.box.O x.rung.box.r x.rung.Y) ⊆ x.rung.T := p.inside
  have way {v w : V} (n : Disc.Next (Depth.Strip.four x.rung.box.a x.rung.box.U x.rung.box.b
      x.rung.X x.rung.box.c x.rung.box.O x.rung.box.r x.rung.Y) v w) :
      (h.sheet a.robust).graph.Adj v w ∨ v ∈ x.rung.T ∧ w ∈ x.rung.T ∧ x.net.Adj v w := by
    have hv := inside n.left
    have hw := inside n.right
    rcases (four_steps nd).mp n with (t | t) | (t | t)
    · exact .inl (x.upper_edge hc cd hk t)
    · exact .inl (x.lower_edge hc cd hk t)
    · exact .inr ⟨hv,hw,t.rel fr.right.chain⟩
    exact .inr ⟨hv,hw,t.rel fr.left.chain⟩
  rcases e with e | ⟨-,e | e⟩
  · exact .inr ⟨e.2.1,e.2.2,e.1⟩
  · exact way e
  exact (way e).imp Adj.symm fun r => ⟨r.2.1,r.1,r.2.2.symm⟩

end Extract

namespace Crown
variable {x : Extract a h W K false k room} {s : Fan.Selection x.w x.l m z (x.l+k+1) δ}
  {F : x.Cut m z} (y : Crown x g s F)

/-- The four sectors contain exactly the edges between rows c and b. -/
theorem sheet_cases (cb : c < b) (bd : b ≤ d) {v w : V}
    (e : (h.sheet a.robust).graph.Adj v w) :
    ((g.sheet a.robust).graph.Adj v w ∨ y.stripGraph.Adj v w) ∨ y.ringGraph.Adj v w := by
  by_cases f : (g.sheet a.robust).graph.Adj v w
  · exact .inl (.inl f)
  have sep : Disjoint (nodes (a.U.wheel c).rim) (nodes (a.U.wheel b).rim) :=
    a.U.apart _ (by omega) _ bd (by omega)
  have st : ((h.sheet a.robust).strip (g.sheet a.robust)).Adj v w := by
    rw [(h.sheet a.robust).strip_iff (g.sheet a.robust) sep,h.sheet_core,g.sheet_core,
      h.supported,g.supported]
    exact ⟨e,.inl f⟩
  rw [← y.sectors.four_cover.tiles] at st
  rcases st with (t | t) | (t | t)
  · exact .inl (.inr (.inl (.inl t)))
  · exact .inr (.inl (.inl (.inl t)))
  · exact .inl (.inr (.inr t))
  exact .inr (.inl (.inr t))

theorem near_edges (fr : x.Framed) (hc : 1 ≤ c) (cb : c < b) (bd : b ≤ d) (hk : 2 ≤ k) {v w : V}
    (e : (h.sheet a.robust).graph.Adj v w ∨ x.whole.Adj v w) :
    ((g.sheet a.robust).graph.Adj v w ∨ y.stripGraph.Adj v w) ∨ y.ringGraph.Adj v w := by
  rcases e with e | e
  · exact y.sheet_cases cb bd e
  rcases x.whole_edge fr hc (by omega) hk e with e | ⟨hv,hw,e⟩
  · exact y.sheet_cases cb bd e
  rcases F.edges hv hw e with t | t | t
  · exact .inr (.inl (.inl (.inr (.inl ⟨e,t⟩))))
  · exact .inl (.inr (.inl (.inr (.inl ⟨e,t⟩))))
  exact .inr (.inr (.inl ⟨e,t⟩))

/-- Conversely, every edge of the ring lies beyond row c or in the
compressed graph. -/
theorem ring_edge (fr : x.Framed) (hc : 1 ≤ c) (cb : c < b) (bd : b ≤ d) (hk : 2 ≤ k) {v w : V}
    (e : y.ringGraph.Adj v w) : (h.sheet a.robust).graph.Adj v w ∨ x.net.Adj v w := by
  have sep : Disjoint (nodes (a.U.wheel c).rim) (nodes (a.U.wheel b).rim) :=
    a.U.apart _ (by omega) _ bd (by omega)
  have sector {v w : V} (t : (sectorTile y.gap).Adj v w ∨ (sectorTile y.gap').Adj v w) :
      (h.sheet a.robust).graph.Adj v w := by
    have st : ((h.sheet a.robust).strip (g.sheet a.robust)).Adj v w := by
      rw [← y.sectors.four_cover.tiles]
      exact t.elim (fun t => .inl (.inr t)) (fun t => .inr (.inr t))
    rw [(h.sheet a.robust).strip_iff (g.sheet a.robust) sep,h.sheet_core,h.supported] at st
    exact st.1
  have up : x.rung.box.U = F.U₀ ++ x.pin true m :: (F.U₁ ++ x.pin true z :: F.U₂) := F.upper
  have lo : x.rung.box.O = F.O₂ ++ x.pin false z :: (F.O₁ ++ x.pin false m :: F.O₀) := F.lower
  have upper {v w : V} (t : Step (Depth.segment x.rung.box.a F.U₀ (x.pin true m)) v w ∨
      Step (Depth.segment (x.pin true z) F.U₂ x.rung.box.b) v w) :
      (h.sheet a.robust).graph.Adj v w := by
    apply x.upper_edge hc (by omega) hk
    rw [up,split_segment,split_segment]
    exact t.imp id .inr
  have lower {v w : V} (t : Step (Depth.segment x.rung.box.c F.O₂ (x.pin false z)) v w ∨
      Step (Depth.segment (x.pin false m) F.O₀ x.rung.box.r) v w) :
      (h.sheet a.robust).graph.Adj v w := by
    apply x.lower_edge hc (by omega) hk
    rw [lo,split_segment,split_segment]
    exact t.imp id .inr
  obtain ⟨_,_,_,p,-,q⟩ := F.patches
  have turn := fun (nd : (Depth.Strip.four x.rung.box.a F.U₀ (x.pin true m) F.P (x.pin false m)
      F.O₀ x.rung.box.r x.rung.Y).Nodup) => nd
  have first {v w : V} (n : Disc.Next (Depth.Strip.four x.rung.box.r x.rung.Y x.rung.box.a F.U₀
      (x.pin true m) F.P (x.pin false m) F.O₀.reverse.reverse) v w) :
      (h.sheet a.robust).graph.Adj v w ∨ x.net.Adj v w := by
    rw [List.reverse_reverse] at n
    have r := n.rotate (Sheet.roll_four (a := x.rung.box.r) (U := x.rung.Y))
    rcases (four_steps (turn p.nd)).mp r with (t | t) | (t | t)
    · exact .inl (upper (.inl t))
    · exact .inl (lower (.inr t))
    · exact .inr (t.rel F.left_line.chain)
    exact .inr (t.rel fr.left.chain)
  have last {v w : V} (n : Disc.Next (Depth.Strip.four x.rung.box.c x.rung.X.reverse x.rung.box.b
      F.U₂.reverse (x.pin true z) F.Q (x.pin false z) F.O₂.reverse) v w) :
      (h.sheet a.robust).graph.Adj v w ∨ x.net.Adj v w := by
    have nd : (Depth.Strip.four x.rung.box.c x.rung.X.reverse x.rung.box.b
        F.U₂.reverse (x.pin true z) F.Q (x.pin false z) F.O₂.reverse).Nodup := by
      have back := (Row.backwards (a := x.pin true z) (U := F.U₂) (b := x.rung.box.b)
        (W := x.rung.X) (c := x.rung.box.c) (O := F.O₂) (d := x.pin false z)
        (L := F.Q.reverse)).simple q.nd
      rw [List.reverse_reverse] at back
      exact (Sheet.roll_four.trans Sheet.roll_four).nodup_iff.mp back
    rcases (four_steps nd).mp n with (t | t) | (t | t)
    · have := step_back t
      rw [List.reverse_reverse] at this
      exact .inr (this.rel fr.right.chain).symm
    · exact .inr (t.rel F.right_line.chain)
    · have := step_back t
      rw [List.reverse_reverse] at this
      exact .inl (upper (.inr this)).symm
    have := step_back t
    rw [List.reverse_reverse] at this
    exact .inl (lower (.inl this)).symm
  rcases e with ((e | e) | e) | e
  · exact .inl (sector (.inl e))
  · rcases e with e | ⟨-,e | e⟩
    · exact .inr e.1
    · exact first e
    exact (first e).imp Adj.symm Adj.symm
  · exact .inl (sector (.inr e))
  rcases e with e | ⟨-,e | e⟩
  · exact .inr e.1
  · exact last e
  exact (last e).imp Adj.symm Adj.symm

end Crown

#print axioms Crown.near_edges
#print axioms Crown.ring_edge
end GNRS.Tiles
