import Proofs.Combinatorics.GNRSTilesRing
import Proofs.Combinatorics.GNRSDepthCapping
import Proofs.Combinatorics.GNRSCylinderSphere
import Proofs.Combinatorics.GNRSRealSuppression
import Proofs.Combinatorics.GNRSColumnGeometryPlanar

/-!
# Planarity with all boundary poles retained

Cap a surface of genus zero and use the uncut flag map. Original
labels outside the support need no special positions. Subdivisions
introduced by the gluing are omitted by taking only the edges
between the specified original labels and the poles.
-/

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph List Disc Depth Depth.Strip

universe u
variable {V : Type u} {G H : SimpleGraph V}
  {L M N W U O X Y : List V} {a b c d x y e f : V}
  {S T : Set V} {F : Set (List V)}
open Vortex

variable {p q : ℕ}

/-- Keep the old graph and join each new pole to the corresponding
boundary. No additional edges between old vertices are added. -/
def capped (G : SimpleGraph V) (R : Fin q → List V) : SimpleGraph (V ⊕ Fin q) where
  Adj
    | .inl x, .inl y => G.Adj x y
    | .inl x, .inr i | .inr i, .inl x => x ∈ R i
    | .inr _, .inr _ => False
  symm := by
    constructor
    rintro (x|i) (y|j) h
    · exact (show G.Adj x y from h).symm
    all_goals exact h
  loopless := by
    constructor
    rintro (x|i) h
    · exact (show G.Adj x x from h).ne rfl
    exact h

/-- A genus-zero flag map realizes the labelled graph if every
edge lifts. Isolated labels may be outside the map. -/
theorem planar_labels {W Z : Type*} [Finite W] (C : Cap W 0 p) (live : C.T.Nonempty)
    (η : C.Y ⊕ Fin C.q → Z) (unique : Function.Injective η) (label : V → Z) (inj : Function.Injective label)
    (cover : ∀ x y, G.Adj x y → ∃ a b, (auxiliary C.F C.Y C.T C.π).Adj a b ∧
      η a = label x ∧ η b = label y) : Trace.TwoExcluded G := by
  obtain ⟨u,hu⟩ := live
  let o := C.flag ⟨u,hu⟩
  have : Nonempty (Fin C.r) := ⟨o⟩
  have pl : C.D.Plane ∅ := by
    refine ⟨Set.empty_subset _,fun i => C.D.place_b (Set.notMem_empty _),?_⟩
    rw [C.D.empty_count C.connected,Set.ncard_empty]
    have e := C.euler
    have := C.genus_le
    omega
  have names (x : V) : ∃ i, x ∈ G.support → η (C.D.tail i) = label x := by
    by_cases hx : x ∈ G.support
    · obtain ⟨y,e⟩ := G.mem_support.mp hx
      obtain ⟨a,b,k,left,_⟩ := cover _ _ e
      obtain ⟨i,h,_⟩ := C.D.onto _ _ k
      exact ⟨i,fun _ => (congrArg η h).trans left⟩
    exact ⟨o,fun h => (hx h).elim⟩
  choose i name using names
  -- Different flags at a named vertex have the same location.
  -- To use this in the reverse direction we ask for unique vertex labels.
  suffices Nonempty (C.D.Located ∅ G) by exact this.some.excluded C.connected
  refine ⟨⟨pl,fun x => C.D.place ∅ (i x),?_,?_⟩⟩
  · intro x hx y hy e
    apply inj
    rw [← name x hx,← name y hy,C.D.place_empty.mp e]
  intro x y e
  obtain ⟨a,b,k,left,right⟩ := cover _ _ e
  obtain ⟨j,h,t⟩ := C.D.onto _ _ k
  exact ⟨j,pl.based (unique ((congrArg η h).trans (left.trans (name x e.mem_support_left).symm))),
    pl.based (unique ((congrArg η t).trans (right.trans (name y e.mem_support_right).symm)))⟩

/-- The planarity exclusion passes to the old vertices by the
inclusion into the graph with its poles. -/
theorem uncapped {R : Fin q → List V} (h : Trace.TwoExcluded (capped G R)) :
    Trace.TwoExcluded G := by
  constructor
  · exact fun m => h.1 (m.injective_map Sum.inl Sum.inl_injective (fun _ _ e => e))
  exact fun m => h.2 (m.injective_map Sum.inl Sum.inl_injective (fun _ _ e => e))

#print axioms capped
#print axioms planar_labels
#print axioms uncapped

end GNRS.Tiles
