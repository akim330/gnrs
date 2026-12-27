import Proofs.Combinatorics.GNRSDepthCap
import Proofs.Combinatorics.GNRSVortexBaseExcluded
import Proofs.Combinatorics.GNRSColumnGeometryCompress

/-!
# The graph carried by a polygonal disk is planar

Close the patch at a new pole. The empty cut of the resulting
sphere has exactly one location per vertex. This permits the
minor exclusion theorem for flag maps to be applied directly
on the original vertex type, allowing isolated labels.
-/

noncomputable section
open scoped Classical
namespace GNRS
open SimpleGraph Vortex Set

variable {V W I : Type*} {G : SimpleGraph V} {Q : SimpleGraph W} {S : Set V}
  {p : ℕ} {L : List V} {F : Set (List V)}

/-- Identify an uncut map's boundary components with its vertices. -/
lemma Vortex.FlagMap.empty_count (D : FlagMap Q I) [Nonempty I] (gc : Q.Connected) :
    Nat.card (D.boundary ∅) = Nat.card W := by
  choose r h using D.tail_surjective gc
  symm
  apply Nat.card_congr (Equiv.ofBijective (fun x => D.place ∅ (r x)) ?_)
  constructor
  · intro a b e
    simpa only [h] using D.place_empty.mp e
  intro y
  obtain ⟨i,rfl⟩ := D.place_onto ∅ y
  exact ⟨D.tail i,D.place_empty.mpr (h _)⟩

namespace Depth.Cap

variable [Finite V] (C : Cap V 0 p)

theorem planar (live : C.T.Nonempty) : Trace.TwoExcluded (Steiner.internal C.F C.Y) := by
  obtain ⟨u,hu⟩ := live
  let o := C.flag ⟨u,hu⟩
  have : Nonempty (Fin C.r) := ⟨o⟩
  have pl : C.D.Plane ∅ := by
    refine ⟨empty_subset _,fun i => C.D.place_b (notMem_empty _),?_⟩
    rw [C.D.empty_count C.connected,ncard_empty]
    have e := C.euler
    have := C.genus_le
    omega
  choose r h using C.D.tail_surjective C.connected
  let i (x : V) := if hx : x ∈ C.Y then r (.inl ⟨x,hx⟩) else o
  have val (x) (hx : x ∈ C.Y) : C.D.tail (i x) = .inl ⟨x,hx⟩ := by
    simp only [i,dite_eq_left hx,h]
  suffices Nonempty (C.D.Located ∅ (Steiner.internal C.F C.Y)) by
    exact this.some.excluded C.connected
  refine ⟨⟨pl,fun x => C.D.place ∅ (i x),?_,?_⟩⟩
  · intro x hx y hy e
    obtain ⟨_,ex⟩ := (Steiner.internal C.F C.Y).mem_support.mp hx
    obtain ⟨_,ey⟩ := (Steiner.internal C.F C.Y).mem_support.mp hy
    have w := C.D.place_empty.mp e
    rw [val _ ex.2.1,val _ ey.2.1] at w
    exact congrArg Subtype.val (Sum.inl.inj w)
  intro x y e
  obtain ⟨j,u,v⟩ := C.D.onto _ _ ((auxiliary_ordinary ⟨x,e.2.1⟩ ⟨y,e.2.2⟩).mpr e.1)
  exact ⟨j,pl.based (u.trans (val x e.2.1).symm),pl.based (v.trans (val y e.2.2).symm)⟩

end Depth.Cap

theorem Disc.Patch.planar [Finite V] (h : Disc.Patch G S L F) :
    Trace.TwoExcluded (Steiner.internal G S) := by
  have patch : Disc.Patch G S (List.ofFn L.get) F := by rwa [List.ofFn_get]
  have live : (Depth.Circle.cap patch).T.Nonempty := by
    rw [Depth.Circle.ports]
    have := h.long
    exact ⟨_,⟨⟨0,by omega⟩,rfl⟩⟩
  exact Column.excluded_subgraph ((Depth.Circle.cap patch).planar live)
    (fun _ _ e => ⟨Depth.Circle.base patch e.1,e.2⟩)


#print axioms Vortex.FlagMap.empty_count
#print axioms Depth.Cap.planar
#print axioms Disc.Patch.planar

end GNRS
