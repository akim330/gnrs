import Proofs.Combinatorics.GNRSTilesCap

/-!
# From zero genus and listed rims to planarity of the pole graph

Each pole is adjacent precisely to its own perimeter in the graph
under consideration. The embedding may contain extra vertices.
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

variable {q : ℕ} {R : Fin q → List V}

/-- Inside the larger capped mesh, map each old label by the
surface labelling and each new pole by its index. -/
theorem planar_surface (A : Surface S (Set.range R) (0+q)) (P : Perimeters R)
    (positive : 0 < q) (edges : ∀ x y, G.Adj x y → A.Edge x y) :
    Trace.TwoExcluded (capped G R) := by
  let _ := A.finite
  obtain ⟨D⟩ := A.capping P
  let C := D.cap P (p := q) (m := 0) (le_max_right _ _) le_rfl
  let i : Fin q := ⟨0,positive⟩
  let j : Fin (R i).length := ⟨0,(show 0 < 3 by decide).trans_le (P.long i)⟩
  have live : C.T.Nonempty := ⟨_,(Perimeters.site A.label R i j).property⟩
  let label : V ⊕ Fin q → A.W ⊕ Fin q := Sum.map A.label id
  have injective : Function.Injective label := by
    rintro (x|a) (y|b) eq
    · exact congrArg Sum.inl (A.injective (Sum.inl.inj eq))
    · cases eq
    · cases eq
    exact congrArg Sum.inr (Sum.inr.inj eq)
  have spoke (x : V) (i : Fin q) (h : x ∈ R i) :
      ∃ u : A.base, A.crown.Adj (.inl u) (.inr i) ∧ u.val = A.label x := by
    have here := List.mem_map.mpr (show ∃ y ∈ R i, A.label y = A.label x from ⟨x,h,rfl⟩)
    let u : A.base := ⟨A.label x,A.ports P ⟨i,here⟩⟩
    exact ⟨u,(P.spoke A.injective _ i).mpr here,rfl⟩
  apply planar_labels C live A.mark A.mark_inj label injective
  rintro (x|a) (y|b) e
  · have h := edges x y e
    exact ⟨.inl ⟨A.label x,A.mesh.first h⟩,.inl ⟨A.label y,A.mesh.last h⟩,h,rfl,rfl⟩
  · obtain ⟨u,k,r⟩ := spoke x b e
    exact ⟨.inl u,.inr b,k,congrArg Sum.inl r,rfl⟩
  · obtain ⟨u,k,r⟩ := spoke y a e
    exact ⟨.inr a,.inl u,k.symm,rfl,congrArg Sum.inl r⟩
  cases e

/-- The unrestricted old graph inherits the same exclusion. -/
theorem Disk.planar (D : Disk G S L) :
    Trace.TwoExcluded (capped G (fun _ : Fin 1 => L)) := by
  have P : Perimeters (fun _ : Fin 1 => L) :=
    ⟨fun _ => D.nd,fun _ => D.long,fun _ _ _ _ _ => Subsingleton.elim _ _⟩
  obtain ⟨A,h⟩ := D.model
  exact planar_surface (A.reindex (by simp)) P (by decide) (fun x y => (h x y).mpr)

/-- The lower boundary is numbered zero, and the upper one one. -/
def rims (L M : List V) (i : Fin 2) := if i = 0 then L else M

theorem Ring.perimeters (D : Ring G S L M) : Perimeters (rims L M) := by
  refine ⟨?_,?_,?_⟩
  · intro i
    unfold rims
    split
    · exact D.separate.first
    exact D.separate.second
  · intro i
    unfold rims
    split
    · exact D.separate.long
    exact D.separate.tall
  intro i j x hi hj
  unfold rims at hi hj
  split at hi <;> split at hj
  · omega
  · exact (Set.disjoint_left.mp D.separate.apart hi hj).elim
  · exact (Set.disjoint_left.mp D.separate.apart hj hi).elim
  omega

theorem Ring.planar (D : Ring G S L M) : Trace.TwoExcluded (capped G (rims L M)) := by
  have eq : {L,M} = Set.range (rims L M) := by
    ext X
    constructor
    · rintro (rfl|h)
      · exact ⟨0,rfl⟩
      exact ⟨1,(Set.mem_singleton_iff.mp h).symm⟩
    rintro ⟨i,rfl⟩
    unfold rims
    split <;> simp
  obtain ⟨A,h⟩ := D.model
  exact planar_surface (A.reindex eq) D.perimeters (by decide) (fun x y => (h x y).mpr)

#print axioms planar_surface
#print axioms Disk.planar
#print axioms rims
#print axioms Ring.perimeters
#print axioms Ring.planar

end GNRS.Tiles
