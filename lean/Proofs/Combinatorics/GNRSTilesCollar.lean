import Proofs.Combinatorics.GNRSTilesSlide
import Proofs.Combinatorics.GNRSDepthBiclique

/-!
# A collar inside one active society

The closed annulus and the remaining society share precisely the
new boundary. Edges between vertices of the new boundary may be
assigned to either piece. No additional apices are necessary.
-/

noncomputable section
open scoped Classical
namespace GNRS.Depth
open SimpleGraph Disc Function

universe u
variable {V : Type u} {q d n : ℕ} {i j : Fin q}
  {S T C Z K : Set V} {G H P F : SimpleGraph V}
  {L : Fin q → List V} {cell : Fin q → Set V} {E : Fin q → SimpleGraph V}
  {A : Surface S (Set.range L) d} {M N : List V}

namespace Surface

/-- A layer that can be absorbed without changing the ambient graph. -/
structure Collar (H : SimpleGraph V) (K : Set V) (N : List V)
    (P : SimpleGraph V) (T : Set V) (M : List V)
    (F : SimpleGraph V) (C : Set V) : Prop where
  ring : Tiles.Ring P T N M
  cover : T ∪ C = K
  meet : T ∩ C = nodes M
  edges : ∀ x ∈ K, ∀ y ∈ K, H.Adj x y → P.Adj x y ∨ x ∈ C ∧ y ∈ C ∧ F.Adj x y

namespace Collar
variable (c : Collar H K N P T M F C)
include c

theorem layer : T ⊆ K := Set.subset_union_left.trans c.cover.subset

theorem rest : C ⊆ K := Set.subset_union_right.trans c.cover.subset

theorem touch (h : S ∩ K = nodes N) : S ∩ T = nodes N := by
  exact Set.Subset.antisymm ((Set.inter_subset_inter Set.Subset.rfl c.layer).trans h.subset)
    (fun _ hx => ⟨(h.superset hx).1,c.ring.inside hx⟩)

theorem next (h : S ∩ K = nodes N) : (S ∪ T) ∩ C = nodes M := by
  rw [Set.union_inter_distrib_right,← c.meet]
  exact Set.union_eq_self_of_subset_left fun _ hx =>
    ⟨c.ring.inside (h.subset ⟨hx.1,c.rest hx.2⟩),hx.2⟩

/-- Leave the original graph in use inside the remaining vertex set. -/
theorem keep :
    Collar H K N P T M H C := by
  refine ⟨c.ring,c.cover,c.meet,?_⟩
  intro x hx y hy e
  exact (c.edges x hx y hy e).imp_right fun v => ⟨v.1,v.2.1,e⟩

variable (b : Collar (E i) (cell i) (L i) P T M F C)
omit c
include b

theorem shrink (j : Fin q) : update cell i C j ⊆ cell j := by
  by_cases eq : j = i
  · subst j
    rw [update_self]
    exact b.rest
  rw [update_of_ne eq]

/-- No change to the vertex set used by the ambient graph. -/
theorem area (S : Set V) :
    unionCells (S ∪ T) (update cell i C) = unionCells S cell := by
  ext x
  constructor
  · rintro ((s|t)|⟨j,h⟩)
    · exact .inl s
    · exact .inr ⟨i,b.layer t⟩
    exact .inr ⟨j,b.shrink j h⟩
  rintro (s|⟨j,h⟩)
  · exact .inl (.inl s)
  by_cases eq : j = i
  · subst j
    rcases b.cover.superset h with e|e
    · exact .inl (.inr e)
    exact .inr ⟨i,by rwa [update_self]⟩
  exact .inr ⟨j,by rwa [update_of_ne eq]⟩

theorem faithful (ok : Faithful G Z cell E)
    (real : ∀ x ∈ C, ∀ y ∈ C, F.Adj x y → (E i).Adj x y) :
    Faithful G Z (update cell i C) (update E i F) := by
  intro j
  by_cases eq : j = i
  · subst j
    rw [update_self,update_self]
    exact fun x hx y hy e => ok i x (b.rest hx) y (b.rest hy) (real _ hx _ hy e)
  rw [update_of_ne eq,update_of_ne eq]
  exact ok j

#print axioms Collar
#print axioms layer
#print axioms rest
#print axioms touch
#print axioms next
#print axioms keep
#print axioms shrink
#print axioms area
#print axioms faithful

end Collar
end Surface
end GNRS.Depth
