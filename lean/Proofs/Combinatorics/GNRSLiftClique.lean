import Proofs.Combinatorics.GNRSLiftInduced

/-!
# Uniform excluded clique order after compression

First forbid the balanced complete bipartite graph of side t.
The same exclusion passes through every order-three compression.
Only when an actual clique parameter is needed do we spend the
factor two to convert back.
-/

noncomputable section
open scoped Classical
namespace GNRS.Lift
open SimpleGraph Disc Set

variable {I V : Type*} {F : SimpleGraph I} {G H : SimpleGraph V}
  {D K C L S : Set V} {B : I → Set V} {i j k l : I} {x y z : V}

open Problem

/-- Pair up the two banks. Each pair forms a connected branch,
and each required adjacency has one end on each bank. -/
theorem pairs (I : Type*) :
    Minor (⊤ : SimpleGraph I) (completeBipartiteGraph I I) := by
  let H := completeBipartiteGraph I I
  let A (i : I) : Set (I ⊕ I) := {Sum.inl i,Sum.inr i}
  have cross (i j : I) : H.Adj (Sum.inl i) (Sum.inr j) := by
    simp [H,completeBipartiteGraph]
  refine ⟨A,?_,?_,?_⟩
  · exact fun i => insert_connected (point H (.inr i)) rfl (cross i i)
  · intro i j ne
    apply Set.disjoint_left.mpr
    rintro x
    cases x <;> simp [A] <;> grind
  exact fun i j _ => ⟨_,.inl rfl,_,.inr rfl,cross i j⟩

/-- Two disjoint banks in the complete graph of order 2t. -/
theorem banks (t : ℕ) :
    Minor (completeBipartiteGraph (Fin t) (Fin t)) (⊤ : SimpleGraph (Fin (t+t))) := by
  let f : Fin t ⊕ Fin t ≃ Fin (t+t) := finSumFinEquiv
  refine ⟨fun i => {f i},fun _ => point _ _,?_,?_⟩
  · exact fun _ _ ne => Set.disjoint_singleton.mpr (f.injective.ne ne)
  exact fun i j h => ⟨f i,rfl,f j,rfl,f.injective.ne h.ne⟩

/-- Clique exclusion in the ambient graph still bounds the sizes
of clique models in every such torso, uniformly in its number of
discarded components. -/
theorem excluded [Finite V] {t : ℕ} (small : Small G D K) (sub : K ⊆ D)
    (no : ¬Minor (⊤ : SimpleGraph (Fin t)) G) :
    ¬Minor (⊤ : SimpleGraph (Fin (t+t))) ((torso G (D \ K)).induce K) := by
  intro h
  have bip := lift_biclique small sub ((banks t).trans h)
  exact no (((pairs (Fin t)).trans bip).injective_map Subtype.val Subtype.val_injective
    (fun _ _ e => e))


#print axioms pairs
#print axioms banks
#print axioms excluded

end GNRS.Lift
