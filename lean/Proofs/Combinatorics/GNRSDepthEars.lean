import Proofs.Combinatorics.GNRSDepthBanks

/-!
# Assembly of a cylindrical rendition on a surface

Glue all the ear disks, retaining the other holes of the surface.
The exposed final rim can be used directly with nested minimum
separations. A graph edge shared by two banks is still present on
its original labels, even if it is an interior chord in both.
-/

noncomputable section
open scoped Classical
namespace GNRS.Ear
open SimpleGraph Disc Depth List

universe u
variable {V : Type u} {G : SimpleGraph V} {S D E K : Set V} {a c x y : V}
  {L P W O : List V} {k d : ℕ} {F R : Set (List V)}

/-- The result is a larger surface and a bounded-depth society.
Their overlap is exactly the final rim. -/
structure Assembled (G : SimpleGraph V) (k : ℕ) (S : Set V)
    (A : Surface K (insert L R) d) where
  base : Set V
  cell : Set V
  rim : List V
  surf : Surface base (insert rim R) d
  old : K ⊆ base
  sub : cell ⊆ S
  cover : base ∪ cell = K ∪ S
  meet : base ∩ cell = nodes rim
  nd : rim.Nodup
  long : 3 ≤ rim.length
  depth : Bounded (Steiner.internal G cell) rim.get k
  kept : ∀ x y, A.Edge x y → surf.Edge x y
  edges : ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → surf.Edge x y ∨ x ∈ cell ∧ y ∈ cell

/-- Assembly does not change the Euler parameter or the untouched
holes. The input to the induction is just a rendition and the
specified intersection with the ambient patch. -/
theorem Rendition.assemble [Finite V] (r : Rendition G k S L)
    (A : Surface K (insert L R) d) (meet : K ∩ S = nodes L)
    (off : ∀ x y, Rim R x y → x ∉ S) : Nonempty (Assembled G k S A) := by
  induction r generalizing K with
  | @vortex S L nd long _ depth =>
    exact ⟨⟨K,S,L,A,Set.Subset.rfl,Set.Subset.rfl,rfl,meet,nd,long,depth,
      fun _ _ h => h,fun _ x _ y _ => .inr ⟨x,y⟩⟩⟩
  | @peel S D E a c L W O P F cut disk _ ih =>
    obtain ⟨B,sides⟩ := A.extend disk (cut.interval disk) (cut.old_meet meet)
      (fun x y e z => off x y e (cut.disk_sub z))
    obtain ⟨C⟩ := ih B (cut.new_meet meet) (fun x y e z => off x y e (cut.smaller.subset z))
    refine ⟨⟨C.base,C.cell,C.rim,C.surf,Set.subset_union_left.trans C.old,
      C.sub.trans cut.smaller.subset,C.cover.trans cut.banks,C.meet,C.nd,C.long,C.depth,
      fun x y e => C.kept x y ((sides x y).mpr (.inl e)),?_⟩⟩
    intro x hx y hy e
    rcases cut.on_side hx hy e with h|h
    · exact .inl (C.kept x y ((sides x y).mpr (.inr (Polygons.actual disk h.1 h.2 e))))
    exact C.edges x h.1 y h.2 e

#print axioms Assembled
#print axioms Rendition.assemble

end GNRS.Ear
