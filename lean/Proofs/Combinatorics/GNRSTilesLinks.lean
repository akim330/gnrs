import Proofs.Combinatorics.GNRSTilesBypass
import Proofs.Combinatorics.GNRSTilesDisk

/-!
# Biconnectivity of a disk with its perimeter completed

A corner y-a-z belongs to a simple face. Traversing the rest of
that face gives a bypass from y to z avoiding a. Connectivity of
the link chains these bypasses between arbitrary neighbors.
-/

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph List Disc Set Relation

universe u
variable {V : Type u} {G H K : SimpleGraph V} {S T A B : Set V} {x y z a b c d : V}
  {L M N W U O X Y : List V} {F : Set (List V)}

namespace Biconnected
open Depth

variable (D : Disc.Patch G S L F)
include D

theorem connected : ((tile G S L).induce S).Connected := by
  have long := D.long
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil L (by intro e; simp [e] at long)
  apply Via.gather (D.inside hx)
  intro y hy
  have walk (u v) (e : Side (polygons F) u v) : Via (tile G S L) S u v :=
    (Via.refl _ (Polygons.touches D e).1).step (Polygons.touches D e).2 ((sides D).mp e)
  rcases follow walk (Polygons.connected D (D.inside hx) hy) with rfl|p
  · exact Via.refl _ hy
  exact p

/-- Follow the arc of a face not containing the given vertex. -/
theorem corner (h : Corner F a x y) : Via (tile G S L) (S \ {a}) x y := by
  obtain ⟨f,m,left,right⟩ := h
  obtain ⟨U,W,q⟩ := List.append_of_mem left.right
  have rot : f ~r a :: (W ++ U) := by rw [q]; exact List.isRotated_append
  have nd := D.simple f m
  have old := rot.nodup_iff.mp nd
  have hx : x ∈ W ++ U :=
    (List.mem_cons.mp (rot.mem_iff.mp left.left)).resolve_left (left.ne nd)
  have hy : y ∈ W ++ U :=
    (List.mem_cons.mp (rot.mem_iff.mp right.right)).resolve_left (right.ne nd).symm
  have chain : (W ++ U).IsChain (tile G S L).Adj := by
    apply List.isChain_iff_forall_rel_of_append_cons_cons.mpr
    intro u v p t e
    have step : Step (W ++ U) u v := ⟨p,t,e⟩
    have edge : Next f u v := ((step.append_right [a]).next).rotate rot.symm
    exact (sides D).mp ⟨⟨f,m⟩,.inl edge⟩
  refine Via.along (chain_connected chain (List.ne_nil_of_mem hx)) ?_ hx hy
  intro z hz
  have zf := rot.mem_iff.mpr (List.mem_cons_of_mem _ (mem_nodes.mp hz))
  obtain ⟨t,e⟩ := Next.out ((by decide : 2 ≤ 3).trans (D.size _ m)) zf
  exact ⟨((D.uses z t).mp ⟨f,m,e⟩).1,fun eq => (List.nodup_cons.mp old).1
    ((show z = a from eq) ▸ mem_nodes.mp hz)⟩

theorem single : Biconnected (tile G S L) S := by
  apply of_links (connected D)
  intro a _ x hx y _ ax ay
  have p := D.vertex (Polygons.incidence.mp ((sides D).mpr ax))
    (Polygons.incidence.mp ((sides D).mpr ay))
  rcases follow (fun _ _ h => corner D h) p with rfl|t
  · exact Via.refl _ ⟨hx,ax.ne.symm⟩
  exact t

/-- The original graph suffices if all its perimeter edges
already exist. -/
theorem original (boundary : ∀ x y, Border L x y → G.Adj x y) : Biconnected G S :=
  (single D).mono (fun _ _ _ _ e => e.elim And.left (fun h => boundary _ _ h.2))

#print axioms connected
#print axioms corner
#print axioms single
#print axioms original

end Biconnected
end GNRS.Tiles
