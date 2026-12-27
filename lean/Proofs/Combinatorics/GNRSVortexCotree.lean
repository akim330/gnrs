import Proofs.Combinatorics.GNRSVortexComplement
import Proofs.Combinatorics.GNRSVortexJoinList

/-!
# Tree and cotree with primal representatives in deletion order

For `sub:cut` in `Papers/gnrs-article.tex`, greedily choose a
crossing of a nontree edge joining two distinct current faces. The
complementary connectivity lemma supplies such a crossing whenever
more than one class remains. The ordered list of crossings produces
a cotree. Euler's formula then gives exactly g residual edges.

The numerical Euler identity is an explicit hypothesis of this
combinatorial statement. Its genus parameter can be the Euler genus
of either an orientable or a nonorientable cellular drawing.
-/

noncomputable section
namespace GNRS.Vortex.FlagMap
open SimpleGraph

variable {W I : Type*} {G B : SimpleGraph W} (D : FlagMap G I)
  {S U : Set (Sym2 W)}

/-- Along a dual walk crossing only edges of U, if the end flags
have different current classes, some step crosses between classes.
The contrapositive form is convenient for induction on equivalence
closure. -/
lemma available (h : ∀ i j, D.dual U i j) (hn : ¬∀ i j, D.dual S i j) :
    ∃ i, D.edge i ∈ U ∧ ¬ D.dual S i (D.b i) := by
  by_contra none
  apply hn
  intro i j
  have rel := h i j
  induction rel with
  | rel x y he =>
    rcases he with rfl | rfl | ⟨rfl, hu⟩
    · exact D.dual_a x
    · exact D.dual_c x
    · by_contra bad
      exact none ⟨x, hu, bad⟩
  | refl => exact D.dual_refl _
  | symm _ _ _ ih => exact D.dual_symm ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact D.dual_trans ih₁ ih₂

variable [Finite I]

/-- Greedy completion works from any initial crossed set. The
induction measure is the number of classes remaining. -/
theorem finish (h : ∀ i j, D.dual U i j) (S : Set (Sym2 W)) :
    ∃ L, D.Joins S L ∧ D.selected L ⊆ U ∧ ∀ i j, D.dual (S ∪ D.selected L) i j := by
  generalize eq : Nat.card (D.faces S) = n
  induction n using Nat.strong_induction_on generalizing S with
  | ind n ih =>
    by_cases done : ∀ i j, D.dual S i j
    · exact ⟨[], .nil _, by simp, by simpa using done⟩
    obtain ⟨i, hi, hn⟩ := D.available h done
    have lt : Nat.card (D.faces (insert (D.edge i) S)) < n :=
      (D.dual_join_count hn).trans eq |>.le
    obtain ⟨L, hL, sub, all⟩ := ih _ lt _ rfl
    refine ⟨i :: L, .cons hn hL, ?_, ?_⟩
    · rw [D.selected_cons]
      exact Set.insert_subset hi sub
    · rwa [D.selected_step]

variable [Nonempty I] [Finite W]

/-- The cotree uses precisely one fewer edge than there are faces. -/
lemma count_cotree {L : List I} (h : D.Joins ∅ L)
    (all : ∀ i j, D.dual (D.selected L) i j) :
    (D.selected L).ncard + 1 = Nat.card (D.faces ∅) := by
  have hc := h.count
  rw [Set.empty_union, D.single all, add_comm] at hc
  exact hc

/-- Select a cotree disjoint from the given spanning tree. Its
primal representatives are in the order in which the face classes
merge. The remaining edges J are disjoint from both trees and are
exactly as numerous as the genus bound asserts. -/
theorem cotree {g : ℕ} (ht : B.IsTree) (hb : B ≤ G)
    (euler : Nat.card W + Nat.card (D.faces ∅) + g = G.edgeSet.ncard + 2) :
    ∃ J : Set (Sym2 W), J ⊆ G.edgeSet \ B.edgeSet ∧ J.ncard = g ∧
      ∃ L : List I, D.Joins ∅ L ∧ D.selected L = G.edgeSet \ (B.edgeSet ∪ J) ∧
        ∀ i j, D.dual (D.selected L) i j := by
  obtain ⟨L, hL, sub, all⟩ :=
    D.finish (D.complementary (ht.connected.mono hb) ht.isAcyclic) ∅
  rw [Set.empty_union] at all
  let J := (G.edgeSet \ B.edgeSet) \ D.selected L
  refine ⟨J, Set.sdiff_subset, ?_, L, hL, ?_, all⟩
  · have h₁ := D.count_cotree hL all
    have h₂ := ht.ncard_edgeSet_add_one
    have h₃ := Set.ncard_sdiff_add_ncard_of_subset (edgeSet_mono hb)
    have h₄ := Set.ncard_sdiff_add_ncard_of_subset sub
    unfold J
    omega
  · ext e
    constructor
    · intro he
      exact ⟨(sub he).1, fun h => h.elim (sub he).2 (fun h => h.2 he)⟩
    · rintro ⟨he, hn⟩
      by_contra h
      exact hn (.inr ⟨⟨he, fun h => hn (.inl h)⟩, h⟩)

#print axioms available
#print axioms finish
#print axioms count_cotree
#print axioms cotree

end GNRS.Vortex.FlagMap
