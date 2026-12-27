import Proofs.Combinatorics.GNRSGridBrambleMajority

/-!
# A simple path meeting every member of the bramble

To meet one more member, trim the current path until its start is the
unique contact with some old member. A path inside that member can then
reach the new one without repeating any vertex.
-/

namespace GNRS.Grid.Bramble
open SimpleGraph

universe u
variable {V : Type u} {G : SimpleGraph V} {X : Set V} {x y : V}

/-- The vertex set of a walk. -/
def vertices (p : G.Walk x y) : Set V := {z | z ∈ p.support}

@[simp] lemma vertices_nil (G : SimpleGraph V) (x : V) :
    vertices (G := G) (.nil (u := x)) = {x} := by
  ext z
  simp [vertices]

@[simp] lemma vertices_cons {z : V} (e : G.Adj z x) (p : G.Walk x y) :
    vertices (.cons e p) = insert z (vertices p) := by
  ext w
  simp [vertices]

/-- Remove unnecessary initial vertices. The resulting path still visits
the given family, and after its first vertex it misses one member entirely. -/
private lemma trim {F : Set (Set V)} (hne : F.Nonempty) (p : G.Walk x y)
    (hp : p.IsPath) (hit : ∀ S ∈ F, (vertices p ∩ S).Nonempty) :
    ∃ a, ∃ q : G.Walk a y, q.IsPath ∧ (∀ S ∈ F, (vertices q ∩ S).Nonempty) ∧
      ∃ S ∈ F, a ∈ S ∧ ∀ z ∈ q.support.tail, z ∉ S := by
  induction p with
  | @nil x =>
    obtain ⟨S, hS⟩ := hne
    refine ⟨x, .nil, hp, hit, S, hS, ?_, by simp⟩
    simpa using hit S hS
  | @cons x a y e p ih =>
    by_cases h : ∀ S ∈ F, (vertices p ∩ S).Nonempty
    · exact ih ((Walk.cons_isPath_iff _ _).mp hp).1 h
    · push Not at h
      obtain ⟨S, hS, hm⟩ := h
      rw [← Set.not_nonempty_iff_eq_empty] at hm
      refine ⟨x, .cons e p, hp, hit, S, hS, ?_, fun z hz hzS ↦ hm ⟨z, hz, hzS⟩⟩
      obtain ⟨z, hz, hzS⟩ := hit S hS
      rw [vertices_cons] at hz
      rcases hz with rfl | hz
      · exact hzS
      · exact (hm ⟨z, hz, hzS⟩).elim

variable [Fintype V]

/-- Extend a path to one more member of the bramble. The new part is
chosen inside `S`, whose only contact with the trimmed path is its start. -/
private lemma extend {F : Set (Set V)} (hF : F ⊆ majority G X) (hne : F.Nonempty)
    {T : Set V} (hT : T ∈ majority G X) (p : G.Walk x y)
    (hp : p.IsPath) (hit : ∀ S ∈ F, (vertices p ∩ S).Nonempty) :
    ∃ a, ∃ q : G.Walk a y, q.IsPath ∧ ∀ S ∈ insert T F, (vertices q ∩ S).Nonempty := by
  obtain ⟨a, q, hq, hhit, S, hS, ha, htail⟩ := trim hne p hp hit
  obtain ⟨b, hbS, hbT⟩ := meet (hF hS) hT
  obtain ⟨r, hr, hrS⟩ := (hF hS).1 b hbS a ha
  refine ⟨b, r.append q, ?_, ?_⟩
  · rw [Walk.isPath_def, Walk.support_append, List.nodup_append']
    exact ⟨r.isPath_def.mp hr, (q.isPath_def.mp hq).tail,
      fun z hz hz' ↦ htail z hz' (hrS z hz)⟩
  · rintro U (rfl | hU)
    · exact ⟨b, (r.append q).start_mem_support, hbT⟩
    · obtain ⟨z, hz, hzU⟩ := hhit U hU
      exact ⟨z, (Walk.mem_support_append_iff _ _).mpr (Or.inr hz), hzU⟩

/-- Starting from a single vertex and extending one member at a time
gives a simple path through every member of a nonempty subfamily. -/
lemma transversal {F : Set (Set V)} (hF : F ⊆ majority G X) (hne : F.Nonempty) :
    ∃ P, PathSet G P ∧ ∀ S ∈ F, (P ∩ S).Nonempty := by
  induction F, (Set.toFinite F) using Set.Finite.induction_on with
  | empty => simp at hne
  | @insert T F _ _ ih =>
    have hT := hF (Set.mem_insert T F)
    have hF' := Set.Subset.trans (Set.subset_insert T F) hF
    rcases F.eq_empty_or_nonempty with rfl | h
    · obtain ⟨x, hx, _⟩ := meet hT hT
      refine ⟨vertices (G := G) (.nil (u := x)), ⟨x, x, .nil, .nil, rfl⟩, ?_⟩
      simpa using hx
    · obtain ⟨_, ⟨x, y, p, hp, rfl⟩, hit⟩ := ih hF' h
      obtain ⟨a, q, hq, hhit⟩ := extend hF' h hT p hp hit
      exact ⟨vertices q, ⟨a, y, q, hq, rfl⟩, hhit⟩

#print axioms vertices
#print axioms vertices_nil
#print axioms vertices_cons
#print axioms trim
#print axioms extend
#print axioms transversal

end GNRS.Grid.Bramble
