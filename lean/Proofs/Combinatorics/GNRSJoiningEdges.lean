import Proofs.Combinatorics.GNRSJoiningNarrow
import Proofs.Combinatorics.GNRSCappingEdges

/-!
# Edges of a second strip

Every edge in the drawing of a framed second strip lies on one of the two
wheels or belongs to the compressed graph between the rings. In particular
all vertices of the strip lie in the common cell.
-/

noncomputable section
open scoped Classical
namespace GNRS.Flat
open SimpleGraph Disc Set Strip Function List Column Channel Tiles Depth.Strip Depth
  Depth.Surface

variable {V : Type*} [Fintype V] {G P P' : SimpleGraph V}
  {Z K R J S : Set V} {D₀ : Column.Rotation P} {D₁ : Column.Rotation P'}
  {n d a c n' d' a' c' k q w₀ : ℕ} {U : Channel P n d} {T : Channel P' n' d'}
variable {b : ThreeCuts G Z K R D₀ U a c q} {b' : ThreeCuts G Z J S D₁ T a' c' q}

omit [Fintype V] in
/-- A step of a side of the boundary is a step of the circuit. -/
theorem side_step {L M X : List V} {a b x y : V}
    (s : Same L (Depth.Strip.two a X b M)) (nd : L.Nodup)
    (t : Disc.Step (Depth.segment a X b) x y) : Border L x y :=
  s.symm.side (.inl ((two_steps (s.simple nd)).mpr (.inl t)))

omit [Fintype V] in
/-- A vertex with an edge of the compressed graph has an original edge. -/
theorem torso_out {G : SimpleGraph V} {U : Set V} {x y : V} (e : (torso G U).Adj x y) :
    ∃ z, G.Adj x z := by
  rcases e.2 with e | ⟨C,_,t⟩
  · exact ⟨y,e⟩
  obtain ⟨z,_,e⟩ := t.left
  exact ⟨z,e⟩

namespace ThreeCuts.Second
variable {conn : Biconnected P K} {conn' : Biconnected P' J} {x y : V}

theorem upper_step (σ : b.Second b' k w₀) (conn : Biconnected P K)
    (t : Disc.Step (Depth.segment σ.box.a σ.box.U σ.box.b) x y) :
    (b.active.sheet conn).graph.Adj x y := by
  obtain ⟨M,-,s⟩ := σ.order
  exact (b.active.sheet_adj conn).mpr (.inr (side_step s (U.wheel (a+c)).neat t))

theorem lower_step (σ : b.Second b' k w₀) (conn' : Biconnected P' J)
    (t : Disc.Step (Depth.segment σ.box.c σ.box.O σ.box.r) x y) :
    (b'.active.sheet conn').graph.Adj x y := by
  obtain ⟨M,-,s⟩ := σ.order'
  exact (b'.active.sheet_adj conn').mpr (.inr (side_step s (T.wheel (a'+c')).neat t))

theorem box_edge {σ : b.Second b' k w₀} (fr : σ.Framed) (conn : Biconnected P K)
    (conn' : Biconnected P' J) (e : (tile σ.net σ.patch (σ.box.box σ.X σ.Y).rim).Adj x y) :
    ((b.active.sheet conn).graph.Adj x y ∨ (b'.active.sheet conn').graph.Adj x y) ∨
      x ∈ σ.patch ∧ y ∈ σ.patch ∧ σ.net.Adj x y := by
  obtain ⟨_,p⟩ := σ.ladder.patch
  have way {x y : V} (n : Disc.Next (σ.box.box σ.X σ.Y).rim x y) :
      ((b.active.sheet conn).graph.Adj x y ∨ (b'.active.sheet conn').graph.Adj x y) ∨
        x ∈ σ.patch ∧ y ∈ σ.patch ∧ σ.net.Adj x y := by
    have hx := p.inside n.left
    have hy := p.inside n.right
    rcases (four_steps (a := σ.box.a) (U := σ.box.U) (b := σ.box.b) (M := σ.X) (c := σ.box.c)
      (O := σ.box.O) (r := σ.box.r) (N := σ.Y) p.nd).mp n with (t | t) | (t | t)
    · exact .inl (.inl (σ.upper_step conn t))
    · exact .inl (.inr (σ.lower_step conn' t))
    · exact .inr ⟨hx,hy,t.rel fr.right.chain⟩
    exact .inr ⟨hx,hy,t.rel fr.left.chain⟩
  rcases e with e | ⟨-,e | e⟩
  · exact .inr ⟨e.2.1,e.2.2,e.1⟩
  · exact way e
  exact (way e).imp (Or.imp Adj.symm Adj.symm) fun r => ⟨r.2.1,r.1,r.2.2.symm⟩

/-- Every vertex of the strip has an edge of the common graph. -/
theorem patch_live {σ : b.Second b' k w₀} (fr : σ.Framed) (conn : Biconnected P K)
    (conn' : Biconnected P' J) (hx : x ∈ σ.patch) : ∃ z, G.Adj x z := by
  obtain ⟨_,p⟩ := σ.ladder.patch
  -- The drawing is connected and has more than one vertex.
  have long := p.long
  obtain ⟨y,hy,ne⟩ : ∃ y ∈ σ.patch, y ≠ x := by
    by_contra! all
    have nd := p.nd
    have e : (σ.box.box σ.X σ.Y).rim[0]'(by omega) = (σ.box.box σ.X σ.Y).rim[1]'(by omega) :=
      (all _ (p.inside (List.getElem_mem _))).trans (all _ (p.inside (List.getElem_mem _))).symm
    exact absurd ((nd.getElem_inj_iff).mp e) (by decide)
  obtain ⟨w⟩ := (Biconnected.single p).1.preconnected ⟨x,hx⟩ ⟨y,hy⟩
  cases w with
  | nil => exact (ne rfl).elim
  | cons e _ =>
    rcases box_edge fr conn conn' e with (e | e) | ⟨-,-,e⟩
    · exact ⟨_,b.active.sheet_edge conn e⟩
    · exact ⟨_,b'.active.sheet_edge conn' e⟩
    obtain ⟨z,e⟩ := torso_out e
    exact ⟨z,e.1.1.1⟩

#print axioms side_step
#print axioms torso_out
#print axioms box_edge
#print axioms patch_live
end ThreeCuts.Second
end GNRS.Flat
