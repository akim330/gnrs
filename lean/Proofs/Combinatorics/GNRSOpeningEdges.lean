import Proofs.Combinatorics.GNRSOpeningMeet
import Proofs.Combinatorics.GNRSCappingEdges

/-!
# The common society uses only edges of the compressed cell

A side of a piece of the strip is a bar, one end of the strip, or an arc
of row c. All its edges are real. Hence the strip has no exceptional
vertex, and both rings are subgraphs of the compressed cell.
-/

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph List Disc Column Depth Depth.Surface Round Flat Flat.Channel Flat.Channel.Fan
open Steiner Bend Strip Function

universe u
variable {V : Type u} [Fintype V] {G E : SimpleGraph V} {M : List V} {T Z W K : Set V}
  {n d c b k room m z δ : ℕ} {a : Active E T Z M n d} {D : Column.Rotation a.P}
  {h : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel c).rim}
  {g : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel b).rim}

namespace Extract
variable (x : Extract a h W K true k room)

theorem up_edge (hc : 1 ≤ c) (cd : c < d) (hk : 2 ≤ k) {v w : V}
    (t : Step (Depth.segment x.rung.box.a x.rung.box.U x.rung.box.b) v w) :
    (h.sheet a.robust).graph.Adj v w := by
  have rot := x.forward hc cd hk
  exact Halo.rim_edge (((four_steps (rot.nodup_iff.mp (a.U.wheel c).neat)).mpr
    (.inl (.inl t))).rotate rot.symm)

theorem low_edge (hc : 1 ≤ c) (cd : c < d) (hk : 2 ≤ k) {v w : V}
    (t : Step (Depth.segment x.rung.box.c x.rung.box.O x.rung.box.r) v w) :
    (h.sheet a.robust).graph.Adj v w := by
  have rot := x.forward hc cd hk
  exact Halo.rim_edge (((four_steps (rot.nodup_iff.mp (a.U.wheel c).neat)).mpr
    (.inl (.inr t))).rotate rot.symm)

omit [Fintype V] in
theorem line_live {P : SimpleGraph V} {p q v : V} {L : List V} (l : Line P p q L) (ne : p ≠ q)
    (m : v ∈ L) : ∃ w, P.Adj v w := by
  -- The line has two points, and its set of points is connected.
  have c := l.conn
  have two : Nontrivial (nodes L) :=
    ⟨⟨p,l.start⟩,⟨q,l.finish⟩,fun e => ne (congrArg Subtype.val e)⟩
  obtain ⟨w,e⟩ := c.preconnected.exists_adj_of_nontrivial ⟨v,m⟩
  exact ⟨w,e⟩

/-- No vertex of the strip is exceptional. -/
theorem strip_live (fr : x.Framed) : Disjoint x.rung.T Z := by
  have edge {v w : V} (e : x.net.Adj v w) : v ∉ Z :=
    pressed_live (F := h.rest) (fun p q (e : h.rest.Adj p q) => e.2.1) e
  rw [Set.disjoint_left]
  intro v m
  have f := x.rung.ladder.frame
  by_cases rim : v ∈ nodes (x.rung.box.box x.rung.X x.rung.Y).rim
  · have nd : (Depth.Strip.four x.rung.box.a x.rung.box.U x.rung.box.b x.rung.X x.rung.box.c
        x.rung.box.O x.rung.box.r x.rung.Y).Nodup := f.nd
    have ends : x.rung.box.b ≠ x.rung.box.c ∧ x.rung.box.r ≠ x.rung.box.a := by
      simp [Depth.Strip.four,nodup_append] at nd
      grind
    have clean : ∀ v ∈ x.rung.box.seams, v ∉ Z := fun v s =>
      Set.disjoint_left.mp h.flat.clean (h.rim (x.rung.meet.symm.subset s).2).1
    have cases : v ∈ x.rung.box.seams ∨ v ∈ Depth.segment x.rung.box.b x.rung.X x.rung.box.c ∨
        v ∈ Depth.segment x.rung.box.r x.rung.Y x.rung.box.a := by
      change v ∈ nodes (Depth.Strip.four x.rung.box.a x.rung.box.U x.rung.box.b x.rung.X
        x.rung.box.c x.rung.box.O x.rung.box.r x.rung.Y) at rim
      simp [Depth.Strip.four,Corners.seams,Depth.segment] at rim ⊢
      tauto
    rcases cases with s | s | s
    · exact clean v s
    · obtain ⟨w,e⟩ := line_live fr.right ends.1 s
      exact edge e
    obtain ⟨w,e⟩ := line_live fr.left ends.2 s
    exact edge e
  have p := f.robust {v} (Set.singleton_subset_iff.mpr ⟨m,rim⟩) ⟨v,rfl⟩
  obtain ⟨w,-,u,rfl,e⟩ := Set.nonempty_of_ncard_ne_zero (Nat.ne_of_gt (lt_trans (by decide) p))
  exact edge e.symm

end Extract

namespace Crest
variable {x : Extract a h W K true k room} {s : Fan.Selection x.w x.l m z (x.l+k+1) δ}
  {F : x.Cut m z} (y : Crest x g s F)

theorem ring_edge (fr : x.Framed) (hc : 1 ≤ c) (cb : c < b) (bd : b ≤ d) (hk : 2 ≤ k) {v w : V}
    (e : y.outGraph.Adj v w ∨ y.inGraph.Adj v w) :
    (h.sheet a.robust).graph.Adj v w ∨ x.net.Adj v w := by
  have sep : Disjoint (nodes (a.U.wheel c).rim) (nodes (a.U.wheel b).rim) :=
    a.U.apart _ (by omega) _ bd (by omega)
  have sector {v w : V} (t : (sectorTile y.out).Adj v w ∨ (sectorTile y.into).Adj v w) :
      (h.sheet a.robust).graph.Adj v w := by
    have st : ((h.sheet a.robust).strip (g.sheet a.robust)).Adj v w := by
      rw [← y.sectors.four_cover.tiles]
      exact t.elim (fun t => .inr (.inr t)) (fun t => .inl (.inr t))
    rw [(h.sheet a.robust).strip_iff (g.sheet a.robust) sep,h.sheet_core,h.supported] at st
    exact st.1
  have up : x.rung.box.U = F.U₀ ++ x.pin true m :: (F.U₁ ++ x.pin true z :: F.U₂) := F.upper
  have lo : x.rung.box.O = F.O₂ ++ x.pin false z :: (F.O₁ ++ x.pin false m :: F.O₀) := F.lower
  have upper {v w : V} (t : Step (Depth.segment x.rung.box.a F.U₀ (x.pin true m)) v w ∨
      Step (Depth.segment (x.pin true z) F.U₂ x.rung.box.b) v w) :
      (h.sheet a.robust).graph.Adj v w := by
    apply x.up_edge hc (by omega) hk
    rw [up,split_segment,split_segment]
    exact t.imp id .inr
  have lower {v w : V} (t : Step (Depth.segment x.rung.box.c F.O₂ (x.pin false z)) v w ∨
      Step (Depth.segment (x.pin false m) F.O₀ x.rung.box.r) v w) :
      (h.sheet a.robust).graph.Adj v w := by
    apply x.low_edge hc (by omega) hk
    rw [lo,split_segment,split_segment]
    exact t.imp id .inr
  obtain ⟨_,_,_,p,-,q⟩ := F.patches
  have first {v w : V} (n : Disc.Next F.leftBox.rim v w) :
      (h.sheet a.robust).graph.Adj v w ∨ x.net.Adj v w := by
    rcases (four_steps p.nd).mp n with (t | t) | (t | t)
    · exact .inl (upper (.inl t))
    · exact .inl (lower (.inr t))
    · exact .inr (t.rel F.left_line.chain)
    exact .inr (t.rel fr.left.chain)
  have last {v w : V} (n : Disc.Next F.rightBox.rim v w) :
      (h.sheet a.robust).graph.Adj v w ∨ x.net.Adj v w := by
    rcases (four_steps q.nd).mp n with (t | t) | (t | t)
    · exact .inl (upper (.inr t))
    · exact .inl (lower (.inl t))
    · exact .inr (t.rel fr.right.chain)
    have := step_back t
    rw [List.reverse_reverse] at this
    exact .inr (this.rel F.right_line.chain).symm
  -- The rings list the same circuits in the other direction.
  have same₁ : Same (Depth.Strip.four x.rung.box.a x.rung.Y.reverse x.rung.box.r F.O₀.reverse
      (x.pin false m) F.P.reverse (x.pin true m) F.U₀.reverse) F.leftBox.rim := by
    refine .inr ?_
    change _ ~r Depth.Strip.four x.rung.box.a F.U₀ (x.pin true m) F.P (x.pin false m) F.O₀
      x.rung.box.r x.rung.Y
    have := List.isRotated_append (l := F.U₀ ++ x.pin true m :: (F.P ++ x.pin false m ::
      (F.O₀ ++ x.rung.box.r :: x.rung.Y))) (l' := [x.rung.box.a])
    simpa [Depth.Strip.four,Corners.rim] using this
  have same₂ : Same (Depth.Strip.four x.rung.box.c x.rung.X.reverse x.rung.box.b F.U₂.reverse
      (x.pin true z) F.Q (x.pin false z) F.O₂.reverse) F.rightBox.rim := by
    refine .inr ?_
    change _ ~r Depth.Strip.four (x.pin true z) F.U₂ x.rung.box.b x.rung.X x.rung.box.c F.O₂
      (x.pin false z) F.Q.reverse
    have := List.isRotated_append (l := F.O₂ ++ x.pin false z :: F.Q.reverse)
      (l' := x.pin true z :: (F.U₂ ++ x.rung.box.b :: (x.rung.X ++ [x.rung.box.c])))
    simpa [Depth.Strip.four,Corners.rim] using this
  rcases e with (e | e) | (e | e)
  · exact .inl (sector (.inl e))
  · rcases e with e | ⟨-,e⟩
    · exact .inr e.1
    exact (same₁.side e).elim first fun e => (first e).imp Adj.symm Adj.symm
  · exact .inl (sector (.inr e))
  rcases e with e | ⟨-,e⟩
  · exact .inr e.1
  exact (same₂.side e).elim last fun e => (last e).imp Adj.symm Adj.symm

/-- The common graph is part of the compressed cell. -/
theorem graph_le (fr : x.Framed) (hc : 1 ≤ c) (cb : c < b) (bd : b ≤ d) (hk : 2 ≤ k) :
    y.graph ≤ pressed E T W K := by
  have ring {v w : V} (e : y.outGraph.Adj v w ∨ y.inGraph.Adj v w) :
      (pressed E T W K).Adj v w := by
    rcases y.ring_edge fr hc cb bd hk e with e | e
    · have real := h.sheet_edge a.robust e
      have ends {p q : V} (e : (h.sheet a.robust).graph.Adj p q) : p ∈ K := by
        exact x.core (by
          rcases (h.sheet_adj a.robust).mp e with e | e | e
          · exact h.assigned e
          · exact h.rim e.left
          exact h.rim e.right)
      have hv := ends e
      have hw := ends e.symm
      have off {p : V} (m : p ∈ K) : p ∈ T \ W :=
        ⟨x.trim.sub m,Set.disjoint_left.mp x.trim.off m⟩
      exact ⟨⟨real.ne,.inl ⟨real.1,off hv,off hw⟩⟩,hv,hw⟩
    exact a.inner_le h e
  rintro v w ((e | e) | e)
  · exact a.inner_le h e.1
  · exact ring (.inl e)
  exact ring (.inr e)

end Crest

#print axioms Extract.strip_live
#print axioms Crest.ring_edge
#print axioms Crest.graph_le
end GNRS.Tiles
