import Proofs.Combinatorics.GNRSColumnGeometryCone
import Proofs.Combinatorics.GNRSColumnGeometryOuter

/-!
# Three separated connectors force a forbidden minor

This implements the topological part of the two-portal estimate in
`geometry.tex`. Scan a walk from the low set L to the high set C,
resetting the current interior at every new visit to L. Upon reaching
C for the first time, the accumulated interior is nonempty because
the two sets cannot touch. Three disjoint such interiors give the
three vertices on the larger side of K₂,₃.
-/

namespace GNRS.Column
open SimpleGraph Problem Separation.Packing

variable {V : Type*} {G : SimpleGraph V} {L C S T : Set V} {x y : V}

namespace Portal

/-- A candidate interior is connected, avoids both ends and touches
the low set. Its allowed locations are specified by Q. -/
structure Interior (G : SimpleGraph V) (L C : Set V) (Q : V → Prop) (S : Set V) : Prop where
  conn : (G.induce S).Connected
  low : Disjoint L S
  high : Disjoint C S
  loc : ∀ v ∈ S, Q v
  contact : Touches G L S

private theorem singleton (G : SimpleGraph V) (v : V) : (G.induce {v}).Connected := by
  refine (connected_iff_exists_forall_reachable _).mpr ⟨⟨v, rfl⟩, ?_⟩
  rintro ⟨w, hw⟩
  change w = v at hw
  subst w
  exact .rfl

/-- A walk may enter the high set several times. Keep its first
successful connector, regardless of later changes of direction. -/
theorem connector (apart : Disjoint L C) (far : ¬ Touches G L C)
    {Q : V → Prop} (path : Word G.Adj (fun v => v ∈ L ∨ Q v) x y)
    (start : x ∈ L) (stop : y ∈ C) :
    ∃ S, Interior G L C Q S ∧ Touches G C S := by
  have scan : (∃ S, Interior G L C Q S ∧ Touches G C S) ∨
      y ∈ L ∨ ∃ S, Interior G L C Q S ∧ y ∈ S := by
    clear stop
    obtain ⟨_, p⟩ := path
    induction p with
    | refl => exact .inr (.inl start)
    | @tail u v p step ih =>
      obtain ⟨_, e, loc⟩ := step
      rcases ih with done | rest
      · exact .inl done
      rcases loc with low | hv
      · exact .inr (.inl low)
      by_cases low : v ∈ L
      · exact .inr (.inl low)
      by_cases high : v ∈ C
      · rcases rest with hu | ⟨S, h, hu⟩
        · exact (far ⟨u, hu, v, high, e⟩).elim
        exact .inl ⟨S, h, v, high, u, hu, e.symm⟩
      right
      right
      have dl : Disjoint L ({v} : Set V) := Set.disjoint_singleton_right.mpr low
      have dh : Disjoint C ({v} : Set V) := Set.disjoint_singleton_right.mpr high
      rcases rest with hu | ⟨S, h, hu⟩
      · exact ⟨{v}, ⟨singleton G v, dl, dh, by simpa, u, hu, v, rfl, e⟩, rfl⟩
      refine ⟨S ∪ {v}, ⟨connected_induce_union h.conn.preconnected
        (singleton G v).preconnected hu rfl e, Set.disjoint_union_right.mpr ⟨h.low, dl⟩,
        Set.disjoint_union_right.mpr ⟨h.high, dh⟩, ?_, ?_⟩, .inr rfl⟩
      · rintro w (hw | hw)
        · exact h.loc w hw
        · rwa [show w = v from hw]
      · obtain ⟨a, ha, b, hb, hab⟩ := h.contact
        exact ⟨a, ha, b, .inl hb, hab⟩
  rcases scan with done | low | ⟨S, h, hy⟩
  · exact done
  · exact (Set.disjoint_left.mp apart low stop).elim
  · exact (Set.disjoint_left.mp h.high stop hy).elim

/-- Three disjoint interiors constitute a branch-set model. -/
theorem minor (inner : (G.induce L).Connected) (outer : (G.induce C).Connected)
    (apart : Disjoint L C) {Q : Fin 3 → V → Prop}
    (w : ∀ i, ∃ S, Interior G L C (Q i) S ∧ Touches G C S)
    (sep : ∀ i j, i ≠ j → ∀ v, Q i v → ¬ Q j v) :
    Minor (completeBipartiteGraph (Fin 2) (Fin 3)) G := by
  choose S h k using w
  let A : Fin 2 → Set V := Fin.cases L (fun _ => C)
  have dis (i j : Fin 2) (ne : i ≠ j) : Disjoint (A i) (A j) := by
    fin_cases i <;> fin_cases j
    · exact (ne rfl).elim
    · exact apart
    · exact apart.symm
    · exact (ne rfl).elim
  have cross (i : Fin 2) (j : Fin 3) : Disjoint (A i) (S j) := by
    cases i using Fin.cases
    · exact (h j).low
    · exact (h j).high
  have touch (i : Fin 2) (j : Fin 3) : Touches G (A i) (S j) := by
    cases i using Fin.cases
    · exact (h j).contact
    · exact k j
  refine ⟨Sum.elim A S, ?_, ?_, ?_⟩
  · rintro (i | i)
    · cases i using Fin.cases
      · exact inner
      · exact outer
    · exact (h i).conn
  · rintro (i | i) (j | j) ne
    · exact dis i j (fun eq => ne (congrArg Sum.inl eq))
    · exact cross i j
    · exact (cross j i).symm
    · exact Set.disjoint_left.mpr fun v hi hj =>
        sep i j (fun eq => ne (congrArg Sum.inr eq)) v ((h i).loc v hi) ((h j).loc v hj)
  · rintro (i | i) (j | j) e
    · simp at e
    · exact touch i j
    · exact (touch j i).symm
    · simp at e

#print axioms singleton
#print axioms connector
#print axioms minor

end Portal
end GNRS.Column
