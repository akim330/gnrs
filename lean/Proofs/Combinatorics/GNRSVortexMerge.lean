import Proofs.Combinatorics.GNRSVortexDual

/-!
# One allowed crossing merges exactly two face classes

A crossing of an edge joining two previously distinct classes
identifies those classes and no others. We compare the new quotient
with the old quotient after removing one of its elements. This
supplies the exact decrease used to count cotree edges in
`sub:cut` of `Papers/gnrs-article.tex`.
-/

noncomputable section
open scoped Classical
namespace GNRS.Vortex.FlagMap
open SimpleGraph

variable {W I : Type*} {G : SimpleGraph W} (D : FlagMap G I)
  {S : Set (Sym2 W)} {i j k : I}

/-- Keep the class of i as the name for the merged class. -/
def name (S : Set (Sym2 W)) (i : I) (x : D.faces S) : D.faces S :=
  if x = D.face S (D.b i) then D.face S i else x

lemma name_same (S : Set (Sym2 W)) (i : I) :
    D.name S i (D.face S i) = D.name S i (D.face S (D.b i)) := by
  simp [name]

/-- Each newly allowed step preserves the new class name. For the
new edge, its pair of classes agrees up to a swap with the pair at
the selected flag. -/
lemma name_step (h : D.Step (insert (D.edge i) S) j k) :
    D.name S i (D.face S j) = D.name S i (D.face S k) := by
  rcases h with rfl | rfl | ⟨rfl, he | he⟩
  · rw [D.face_eq.mpr (D.dual_a j)]
  · rw [D.face_eq.mpr (D.dual_c j)]
  · rcases Sym2.eq_iff.mp (D.face_pair S he) with ⟨e, f⟩ | ⟨e, f⟩
    · rw [e, f]
      exact D.name_same S i
    · rw [e, f]
      exact (D.name_same S i).symm
  · rw [D.face_eq.mpr (D.dual_b he)]

lemma name_ne (hn : ¬D.dual S i (D.b i)) (x : D.faces S) :
    D.name S i x ≠ D.face S (D.b i) := by
  unfold name
  split
  · exact fun he => hn (D.face_eq.mp he)
  · assumption

/-- Equal names mean the flags are in a common class after the
crossing has been allowed. -/
lemma dual_of_name (h : D.name S i (D.face S j) = D.name S i (D.face S k)) :
    D.dual (insert (D.edge i) S) j k := by
  let U := insert (D.edge i) S
  have step {x y : I} (he : D.face S x = D.face S y) : D.dual U x y :=
    D.dual_mono (Set.subset_insert _ _) (D.face_eq.mp he)
  have across : D.dual U i (D.b i) := D.dual_b (Set.mem_insert _ _)
  unfold name at h
  split at h <;> split at h
  · rename_i ej ek
    exact D.dual_trans (step ej) (D.dual_symm (step ek))
  · rename_i ej _
    exact D.dual_trans (step ej) (D.dual_trans (D.dual_symm across) (step h))
  · rename_i _ ek
    exact D.dual_trans (step h) (D.dual_trans across (D.dual_symm (step ek)))
  · exact step h

/-- The new quotient maps to the complement of the removed name. -/
def merged (hn : ¬D.dual S i (D.b i)) :
    D.faces (insert (D.edge i) S) → ↥(Set.univ \ {D.face S (D.b i)}) :=
  Quot.lift (fun j => ⟨D.name S i (D.face S j), Set.mem_univ _, D.name_ne hn _⟩)
    (fun _ _ h => Subtype.ext (D.name_step h))

theorem merged_bijective (hn : ¬D.dual S i (D.b i)) :
    Function.Bijective (D.merged hn) := by
  constructor
  · intro u v
    refine Quot.induction_on₂ u v ?_
    intro j k h
    apply D.face_eq.mpr
    exact D.dual_of_name (congrArg Subtype.val h)
  · rintro ⟨x, _, hx⟩
    obtain ⟨j, rfl⟩ := Quot.mk_surjective x
    exact ⟨D.face _ j, Subtype.ext (ite_eq_right hx)⟩

/-- One edge between distinct classes reduces the number of faces
by exactly one. -/
theorem dual_join_count [Finite I] (hn : ¬D.dual S i (D.b i)) :
    Nat.card (D.faces (insert (D.edge i) S)) + 1 = Nat.card (D.faces S) := by
  rw [Nat.card_congr (Equiv.ofBijective _ (D.merged_bijective hn))]
  exact (Set.ncard_sdiff_singleton_add_one (Set.mem_univ _)).trans (Set.ncard_univ _)

#print axioms name_same
#print axioms name_step
#print axioms name_ne
#print axioms dual_of_name
#print axioms merged_bijective
#print axioms dual_join_count

end GNRS.Vortex.FlagMap
