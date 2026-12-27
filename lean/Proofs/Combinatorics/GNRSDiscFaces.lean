import Proofs.Combinatorics.GNRSDiscStep

/-!
# Gluing families of oriented faces

No directed edge is used twice across the join. At any vertex shared
by the families, a common incident edge witnesses that their vertex
links meet. The lemma applies to a path or to a more general seam.
-/

noncomputable section
namespace GNRS.Disc
open SimpleGraph Relation Set

variable {V : Type*} {F K : Set (List V)} {x y z : V} {L : List V}

/-- Undirected incidence in the union of the polygons. -/
def Inc (F : Set (List V)) (x y : V) : Prop := Uses F x y ∨ Uses F y x

lemma Uses.mono (u : Uses F x y) (s : F ⊆ K) : Uses K x y := by
  obtain ⟨f,h,e⟩ := u
  exact ⟨f,s h,e⟩

lemma uses_union : Uses (F ∪ K) x y ↔ Uses F x y ∨ Uses K x y := by
  constructor
  · rintro ⟨f,h|h,e⟩
    · exact .inl ⟨f,h,e⟩
    · exact .inr ⟨f,h,e⟩
  · exact fun h => h.elim (fun u => u.mono subset_union_left)
      (fun u => u.mono subset_union_right)

lemma darts_union : darts (F ∪ K) = darts F ∪ darts K := by
  ext
  exact uses_union

lemma inc_union : Inc (F ∪ K) x y ↔ Inc F x y ∨ Inc K x y := by
  simp only [Inc,uses_union]
  tauto

lemma Joins.mono (h : Joins F x y z) (s : F ⊆ K) : Joins K x y z := by
  refine EqvGen.mono ?_ _ _ h
  rintro _ _ ⟨f,hf,a,b⟩
  exact ⟨f,s hf,a,b⟩

/-- The two families have a common incident edge at every common vertex. -/
def Share (F K : Set (List V)) : Prop :=
  ∀ ⦃x y z⦄, Inc F x y → Inc K x z → ∃ w, Inc F x w ∧ Inc K x w

namespace Faces

lemma separate (a : Faces F) (sep : Disjoint (darts F) (darts K)) : Disjoint F K := by
  rw [Set.disjoint_left] at *
  intro f hf kf
  have long := a.size f hf
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil f (by intro e; simp [e] at long)
  obtain ⟨y,e⟩ := Next.out (by omega) hx
  exact sep (a := (x,y)) ⟨f,hf,e⟩ ⟨f,kf,e⟩

lemma cross (a : Faces F) (b : Faces K) (meet : Share F K)
    (u : Inc F x y) (v : Inc K x z) : Joins (F ∪ K) x y z := by
  obtain ⟨w,fw,kw⟩ := meet u v
  exact .trans _ w _ ((a.vertex u fw).mono subset_union_left)
    ((b.vertex kw v).mono subset_union_right)

lemma union (a : Faces F) (b : Faces K) (sep : Disjoint (darts F) (darts K))
    (meet : Share F K) : Faces (F ∪ K) := by
  refine ⟨a.finite.union b.finite,fun f hf => hf.elim (a.simple f) (b.simple f),
    fun f hf => hf.elim (a.size f) (b.size f),?_,?_⟩
  · rintro x y f g (u|u) (v|v) e r
    · exact a.unique u v e r
    · exact (Set.disjoint_left.mp sep (show (x,y) ∈ darts F from ⟨f,u,e⟩) ⟨g,v,r⟩).elim
    · exact (Set.disjoint_left.mp sep (show (x,y) ∈ darts F from ⟨g,v,r⟩) ⟨f,u,e⟩).elim
    · exact b.unique u v e r
  · intro x y z u v
    rcases inc_union.mp u with u|u <;> rcases inc_union.mp v with v|v
    · exact (a.vertex u v).mono subset_union_left
    · exact a.cross b meet u v
    · exact .symm _ _ (a.cross b meet v u)
    · exact (b.vertex u v).mono subset_union_right

end Faces

#print axioms Uses.mono
#print axioms uses_union
#print axioms darts_union
#print axioms inc_union
#print axioms Joins.mono
#print axioms Faces.separate
#print axioms Faces.cross
#print axioms Faces.union
end GNRS.Disc
