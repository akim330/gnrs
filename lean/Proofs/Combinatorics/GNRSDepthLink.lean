import Proofs.Combinatorics.GNRSDepthPanels

/-!
# The corner graph on the neighbors of one vertex

When a cellular graph comes without poles, an existing vertex
can serve as the pole. Its old incident edges then serve as the
spokes. Here we use the single-orbit property of the flags at the
vertex. Changing side stays at the same neighbor and changing
corner gives an edge or keeps the same neighbor.
-/

noncomputable section
open scoped Classical
namespace GNRS.Depth
open SimpleGraph Vortex

universe u
variable {V : Type u}

namespace Plain
variable {G : SimpleGraph V} {r g p w m : ℕ}


/-- At each edge directed out of o, mark either of its two flags. -/
structure Marks (D : FlagMap G (Fin r)) (o : V) where
  flag : G.neighborSet o → Fin r
  start : ∀ t, D.tail (flag t) = o
  finish : ∀ t, D.tail (D.a (flag t)) = t.val

theorem marks (D : FlagMap G (Fin r)) (o : V) : Nonempty (Marks D o) := by
  have ex (t : G.neighborSet o) := D.onto o t.val t.property
  choose f hf hg using ex
  exact ⟨⟨f,hf,hg⟩⟩

namespace Marks
variable {D : FlagMap G (Fin r)} {o : V} (A : Marks D o)

theorem at_end (i : Fin r) (hi : D.tail i = o) :
    ∃ t : G.neighborSet o, D.tail (D.a i) = t.val :=
  ⟨⟨_,hi ▸ D.adj i⟩,rfl⟩

theorem link (i j : Fin r) (hi : D.tail i = o) (hj : D.tail j = o) :
    ∀ x y : G.neighborSet o, D.tail (D.a i) = x.val → D.tail (D.a j) = y.val →
      (D.old A.flag).Reachable x y := by
  have rel := (D.vertex i j).mp (hi.trans hj.symm)
  clear hj
  induction rel with
  | rel i j e =>
    intro x y hx hy
    by_cases eq : x = y
    · subst y
      exact .rfl
    rcases e with rfl | rfl
    · rw [D.ab,D.tail_b] at hy
      exact (eq (Subtype.ext (hx.symm.trans hy))).elim
    refine Adj.reachable ⟨eq,i,D.c i,?_,?_,rfl⟩
    · exact D.pair (A.flag x) i ((A.start x).trans hi.symm) ((A.finish x).trans hx.symm)
    exact D.pair (A.flag y) (D.c i) ((A.start y).trans (hi.symm.trans (D.tail_c i).symm))
      ((A.finish y).trans hy.symm)
  | refl =>
    intro x y hx hy
    have eq : x = y := Subtype.ext (hx.symm.trans hy)
    subst y
    exact .rfl
  | symm i j e ih =>
    intro x y hx hy
    exact (ih (((D.vertex i j).mpr e).trans hi) y x hy hx).symm
  | trans i j k ij _ ih jh =>
    intro x y hx hy
    have atj := ((D.vertex i j).mpr ij).symm.trans hi
    obtain ⟨t,ht⟩ := at_end j atj
    exact (ih hi x t hx ht).trans (jh atj t y ht hy)

theorem connected (h : (G.neighborSet o).Nonempty) : (D.old A.flag).Connected := by
  obtain ⟨x,hx⟩ := h
  have : Nonempty (G.neighborSet o) := ⟨⟨x,hx⟩⟩
  exact ⟨fun t u => A.link (A.flag t) (A.flag u) (A.start t) (A.start u) t u
    (A.finish t) (A.finish u)⟩

#print axioms Marks
#print axioms marks
#print axioms at_end
#print axioms link
#print axioms connected

end Marks
end Plain
end GNRS.Depth
