import Proofs.Combinatorics.GNRSTilesCollar

/-!
# Sliding one active society in an indexed system

The active index and every passive index stay fixed. This also
preserves every attachment to a discarded component, since its
set of neighbors is unchanged and the old base edges survive.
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

namespace System
variable (h : System G Z A cell E) (b : Collar (E i) (cell i) (L i) P T M F C)
include h b

theorem slide_meet (j : Fin q) :
    (S ∪ T) ∩ update cell i C j = nodes (update L i M j) := by
  by_cases eq : j = i
  · subst j
    rw [update_self,update_self]
    exact b.next (h.meet i)
  have dis := (h.apart i j (Ne.symm eq)).mono b.layer Set.Subset.rfl
  rw [update_of_ne eq,update_of_ne eq,Set.union_inter_distrib_right,
    dis.inter_eq,Set.union_empty,h.meet]

theorem slide_orders : Perimeters (update L i M) := by
  constructor
  · intro j
    by_cases eq : j = i
    · subst j
      rw [update_self]
      exact b.ring.separate.second
    rw [update_of_ne eq]
    exact h.orders.nd j
  · intro j
    by_cases eq : j = i
    · subst j
      rw [update_self]
      exact b.ring.separate.tall
    rw [update_of_ne eq]
    exact h.orders.long j
  intro j k x u v
  by_contra ne
  exact Set.disjoint_left.mp (h.apart j k ne)
    (b.shrink j (((h.slide_meet b j).superset u).2))
    (b.shrink k (((h.slide_meet b k).superset v).2))

/-- Absorb the annulus at index i in a single step. -/
theorem slide :
    ∃ B : Surface (S ∪ T) (Set.range (update L i M)) d,
      System G Z B (update cell i C) (update E i F) ∧
      ∀ x y, B.Edge x y ↔ A.Edge x y ∨ P.Adj x y := by
  have off : ∀ x y, Rim (others L i) x y → x ∉ T := by
    rintro x y ⟨_,⟨j,ne,rfl⟩,e⟩ m
    exact Set.disjoint_left.mp (h.apart j i ne) (h.inside j e.left) (b.layer m)
  obtain ⟨D,k⟩ := (A.focus i).slide b.ring (b.touch (h.meet i)) off
  let B := D.reindex (replace_eq L i M)
  have old : ∀ x y, A.Edge x y → B.Edge x y := fun x y e => (k x y).mpr (.inl e)
  refine ⟨B,⟨fun j l ne => (h.apart j l ne).mono (b.shrink _) (b.shrink _),
    h.slide_meet b,h.slide_orders b,?_,?_⟩,k⟩
  · rw [b.area]
    intro x hx y hy e
    rcases h.edges x hx y hy e with g|⟨j,u,v,g⟩
    · exact .inl (old x y g)
    by_cases eq : j = i
    · subst j
      rcases b.edges x u y v g with m|m
      · exact .inl ((k x y).mpr (.inr m))
      exact .inr ⟨i,by rwa [update_self,update_self]⟩
    exact .inr ⟨j,by rw [update_of_ne eq,update_of_ne eq]; exact ⟨u,v,g⟩⟩
  rw [b.area]
  intro W m
  obtain ⟨s,r,c⟩ := h.holes W m
  exact ⟨s.trans Set.subset_union_left,r,fun _ a _ z ne => old _ _ (c a z ne)⟩

/-- If the remaining graph uses only genuine old cell edges, the
new system satisfies the same graph hypotheses with no apex cost. -/
theorem slide_live (ok : Faithful G Z cell E) (no : NoBiclique G Z n)
    (real : ∀ x ∈ C, ∀ y ∈ C, F.Adj x y → (E i).Adj x y) :
    ∃ B : Surface (S ∪ T) (Set.range (update L i M)) d,
      System G Z B (update cell i C) (update E i F) ∧
      Faithful G Z (update cell i C) (update E i F) ∧ NoBiclique G Z n ∧
      ∀ x y, B.Edge x y ↔ A.Edge x y ∨ P.Adj x y := by
  obtain ⟨B,sys,edges⟩ := h.slide b
  exact ⟨B,sys,b.faithful ok real,no,edges⟩

/-- Keep the old active graph and change only the vertex set and rim. -/
theorem slide_keep (ok : Faithful G Z cell E) (no : NoBiclique G Z n) :
    ∃ B : Surface (S ∪ T) (Set.range (update L i M)) d,
      System G Z B (update cell i C) E ∧ Faithful G Z (update cell i C) E ∧
      NoBiclique G Z n ∧ ∀ x y, B.Edge x y ↔ A.Edge x y ∨ P.Adj x y := by
  simpa only [update_eq_self] using h.slide_live b.keep ok no (fun _ _ _ _ e => e)

#print axioms slide_meet
#print axioms slide_orders
#print axioms slide
#print axioms slide_live
#print axioms slide_keep

end System
end Surface
end GNRS.Depth
