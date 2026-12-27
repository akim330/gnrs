import Proofs.Combinatorics.GNRSTheorem
import Proofs.Combinatorics.GNRSHereditary

/-!
# Prescribed heights for every excluded minor

This is `thm:height` of `Papers/gnrs-article.tex`, the stronger form of
the GNRS theorem in which the one-masses of the law are prescribed up to
a constant. The structure theorem for excluded cliques is stated here
without hypotheses too, since the proof passes through it.

For every finite graph H one factor c, with 0 < c ≤ 1, works for all
finite graphs G without an H minor. A disconnected G is treated one
component at a time, each with its own shortest path metric.
-/

noncomputable section
namespace GNRS
open SimpleGraph Problem

universe u v

/-- Every surgery step, from its six proved stages. -/
theorem stepping (t s : ℕ) : Tiles.SteppingAt.{u} t s :=
  Tiles.stepping_of_parts (Tiles.extracting t s) (Tiles.capping t _ s) (Tiles.opening t s)
    (Tiles.joining (Tiles.thickness_le_chords t)) (Tiles.parting t _ s) (Tiles.closing t _ _ s)

/-- The structure theorem for each excluded clique, with no hypotheses. -/
theorem structure_theorem : StructureTheorem.{u} := by
  apply Tiles.structure_of_steps
  intro t _
  obtain ⟨s₀,h⟩ := Tiles.descentAt_large.{u} t
  obtain ⟨n₀,d⟩ := h (max s₀ (Tiles.rowsBase t)) (le_max_left _ _)
  exact ⟨_,n₀,le_max_right _ _,stepping t _,d⟩

/-- Prescribed heights for connected graphs without a clique minor. -/
theorem uniform_height (k : ℕ) : UniformHeight.{u} k := (structure_theorem k).height

/-- A minor of an induced subgraph is a minor of the graph. The branch
sets are the images under the inclusion. -/
theorem minor_of_induce {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W}
    {s : Set V} (m : Minor H (G.induce s)) : Minor H G := by
  obtain ⟨B,conn,disj,touch⟩ := m
  refine ⟨fun w => Subtype.val '' B w,fun w => ?_,fun i j ne => ?_,fun i j e => ?_⟩
  · let f : (G.induce s).induce (B w) →g G.induce (Subtype.val '' B w) :=
      ⟨fun x => ⟨x.1.1,x.1,x.2,rfl⟩,fun h => h⟩
    refine (conn w).map f ?_
    rintro ⟨_,x,hx,rfl⟩
    exact ⟨⟨x,hx⟩,rfl⟩
  · exact (Set.disjoint_image_iff Subtype.val_injective).mpr (disj i j ne)
  · obtain ⟨x,hx,y,hy,h⟩ := touch i j e
    exact ⟨x,⟨x,hx,rfl⟩,y,⟨y,hy,rfl⟩,h⟩

/-- Prescribed heights for every finite excluded graph H. The factor
is chosen before G. Neither graph needs to be connected or nonempty:
the null H is a minor of every graph, and the null G has no component. -/
theorem prescribed_heights {W : Type v} [Fintype W] (H : SimpleGraph W) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ (V : Type u) [Fintype V] (G : SimpleGraph V),
      ¬ Minor H G → Componentwise G c := by
  classical
  obtain ⟨c,hc,le,h⟩ := uniform_height.{u} (Fintype.card W)
  refine ⟨c,hc,le,fun V _ G no C => ?_⟩
  exact h _ _ C.connected_toSimpleGraph fun m => no (minor_of_induce (minor_of_clique m))

#print axioms stepping
#print axioms structure_theorem
#print axioms uniform_height
#print axioms minor_of_induce
#print axioms prescribed_heights
end GNRS
