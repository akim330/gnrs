import Proofs.Combinatorics.GNRSDepthSplitCount

/-!
# A subdivision preserves all other sides and all open edges

Subdividing an interior edge leaves every boundary cycle unchanged.
The new vertex may be chosen outside the ambient graph, which lets
a construction retain a genuine unsubdivided edge from a second
piece when the two drawings have repeated internal chords.
-/

noncomputable section
open scoped Classical
namespace GNRS.Depth
open SimpleGraph Vortex

universe u
variable {V : Type u}

open Relation Disc
variable {J K W : Type u} {P : J → V → V → Prop} {Q : K → V → V → Prop}
  {S T : Set V} {d e n : ℕ} {x y z t u v : V} {i j k : J}

namespace Mesh
variable (M : Mesh S P d)

variable (edge : Side P x y) (fresh : z ∉ S)
include M fresh


/-- No newly exposed side is introduced by an internal subdivision. -/
theorem split_border (off : ¬Exposed P x y) :
    Exposed (splitEdge P x y z) u v ↔ Exposed P u v := by
  constructor
  · rintro ⟨i,⟨h,n⟩|⟨h,n⟩,one⟩
    · exact ⟨i,h,fun j e => one j (.inl ⟨e,n⟩)⟩
    exact (off ⟨i,h,fun j e => one j (.inr ⟨e,n⟩)⟩).elim
  intro h
  have uz := fun e : u = z => fresh (e ▸ M.first h.side)
  have vz := fun e : v = z => fresh (e ▸ M.last h.side)
  have diff : ¬ Ends x y u v := by
    rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact off h
    exact off (M.border h)
  obtain ⟨i,hi,one⟩ := h
  exact ⟨i,.inl ⟨hi,diff⟩,fun j e => one j ((Split.both uz vz).mp e).1⟩

omit fresh in
theorem split_inside (h : splitEdge P x y z i u v) : u ∈ insert z S := by
  rcases h with ⟨h,_⟩ | ⟨h,k|k⟩
  · exact .inr (M.inside h)
  · exact k.first.elim (fun e => .inr (e ▸ M.inside h)) Or.inl
  exact k.first.elim (fun e => .inr (e ▸ M.inside (M.symm h))) Or.inl

theorem split_distinct (h : splitEdge P x y z i u v) : u ≠ v := by
  rcases h with ⟨h,_⟩ | ⟨h,k|k⟩
  · exact M.distinct h
  · have ne := M.fresh_ne fresh (M.symm h)
    unfold Ends at k
    grind
  have ne := M.fresh_ne fresh h
  unfold Ends at k
  grind

include edge

omit fresh in
theorem split_connected (hu : u ∈ insert z S) (hv : v ∈ insert z S) :
    EqvGen (Side (splitEdge P x y z)) u v := by
  have reach (w : V) (hw : w ∈ insert z S) : EqvGen (Split (Side P) x y z) x w := by
    rcases hw with eq | mem
    · have eq : w = z := eq
      subst w
      exact .rel _ _ (.inr ⟨edge,.inl (.inl ⟨rfl,rfl⟩)⟩)
    exact Split.chain (fun _ _ => M.reverse) (M.connected (M.first edge) mem)
  exact EqvGen.mono (fun _ _ => Split.sides.mpr) _ _
    (.trans _ _ _ (.symm _ _ (reach u hu)) (reach v hv))

theorem subdivide [Finite V] : Mesh (insert z S) (splitEdge P x y z) d := by
  refine ⟨M.finite,fun i _ _ => Split.symm (fun _ _ => @M.symm i _ _),
    fun _ _ _ => M.split_inside,fun _ _ _ => M.split_distinct fresh,?_,
    fun _ _ _ => M.split_turn fresh,?_,fun _ _ _ _ _ => M.split_pair fresh,
    fun _ _ _ => M.split_link fresh,⟨z,.inl rfl⟩,fun _ _ => M.split_connected edge,?_⟩
  · intro j
    obtain ⟨u,v,g⟩ := M.used j
    exact ⟨u,_,Split.step (fun _ _ => @M.symm j _ _) g⟩
  · intro j a b c f h k
    exact Split.connected (fun _ _ => @M.symm j _ _) (fun _ _ _ _ => @M.polygon j _ _ _ _) h k
  rw [Set.ncard_insert_of_notMem fresh,M.split_count edge fresh]
  have := M.euler
  omega

#print axioms split_border
#print axioms split_inside
#print axioms split_distinct
#print axioms split_connected
#print axioms subdivide

end Mesh
end GNRS.Depth
