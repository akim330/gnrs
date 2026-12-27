import Proofs.Combinatorics.GNRSGridBranches
import Proofs.Combinatorics.GNRSGridDemand
import Proofs.Combinatorics.GNRSGridFree

/-!
# The choice of paths for a grid

The given pairwise linkages may pass through third paths and may
intersect one another. In the absence of a tight array in any
spanning subgraph, first thin the family of terminal paths. This
leaves enough alternatives between each pair after all the other
terminals are avoided. Then choose the connecting paths together
in the exterior of the selected terminal paths.
-/

namespace GNRS.Grid
open SimpleGraph Finset
open scoped Classical
universe u

variable {V : Type u} [Fintype V] {G : SimpleGraph V} {a b r d k : ℕ}
  (men : Menger.{u}) (none : ∀ H ≤ G, ¬ TightArray H r d)

include men none in
/-- For each ordered pair there is a short list of unusable third
paths. It may depend on the pair. The diagonal requires no linkage. -/
private lemma forbidden (Q : Fin a → Set V) (paths : ∀ i, PathSet G (Q i))
    (apart : ∀ i j, i ≠ j → Disjoint (Q i) (Q j))
    (links : ∀ i j, i ≠ j → Linkage G (Q i) (Q j) b) (i j : Fin a) :
    ∃ F : Finset (Fin a), F.card ≤ bad d b ∧
      (i ≠ j → ∃ P : Fin b → Set V,
        (∀ l, Passage G Set.univ (Q i) (Q j) (P l)) ∧
        (∀ l m, l ≠ m → Disjoint (P l) (P m)) ∧
        ∀ t ∉ F, (univ.filter fun l => (P l ∩ Q t).Nonempty).card ≤ r) := by
  by_cases ne : i ≠ j
  · obtain ⟨P,pass,dis,small⟩ := avoid men none Q paths apart
      (fun _ => Set.subset_univ _) (links i j ne).bundle
    refine ⟨_,small,fun _ => ⟨P,pass,dis,fun t ht => ?_⟩⟩
    exact le_of_not_gt fun h => ht (mem_filter.mpr ⟨mem_univ _,h.le⟩)
  · exact ⟨∅,by simp,fun h => (ne h).elim⟩

include men none in
/-- Pick one terminal path for each label in `I`. Between any two
nonadjacent terminals retain `k` internally disjoint paths with
interiors outside the whole selection. -/
private lemma terminals (I : Type*) [Fintype I]
    (room : Fintype.card I ^ 3 * (bad d (k + Fintype.card I * r) + 1) < a)
    (linked : LinkedPaths G a (k + Fintype.card I * r)) :
    ∃ Q : I → Set V, (∀ i, PathSet G (Q i)) ∧
      (∀ i j, i ≠ j → Disjoint (Q i) (Q j)) ∧
      ∀ i j, i ≠ j → ¬ Touch G (Q i) (Q j) →
        Bundle G (Outside Q) (Near G (Q i)) (Near G (Q j)) k := by
  obtain ⟨Q,paths,apart,links⟩ := linked
  choose F small good using forbidden men none Q paths apart links
  obtain ⟨f,free⟩ := free_choice I F small room
  have dis (i j : I) (ne : i ≠ j) := apart (f i) (f j) (f.injective.ne ne)
  refine ⟨fun i => Q (f i),fun i => paths _,dis,?_⟩
  intro i j ne far
  obtain ⟨P,pass,sep,light⟩ := good _ _ (f.injective.ne ne)
  exact exterior (fun i => Q (f i)) dis ne far P pass sep
    (fun t it jt => light (f t) (free i j t it jt))

/-- Either a tight array occurs after edge deletions, or the
selected paths support a model with an edge for every pair of
distinct branches, in particular for every grid edge. -/
theorem selection (men : Menger.{u}) : TightSelection.{u} := by
  intro n r d _ _ _
  let I := Fin n × Fin n
  let k := need r d (Fintype.card (I × I))
  let b := k + Fintype.card I * r
  let a := Fintype.card I ^ 3 * (bad d b + 1) + 1
  refine ⟨a,b,?_⟩
  intro V _ G linked
  by_cases found : ∃ H ≤ G, TightArray H r d
  · exact Or.inl found
  right
  have none : ∀ H ≤ G, ¬ TightArray H r d := fun H le arr => found ⟨H,le,arr⟩
  obtain ⟨Q,paths,apart,links⟩ := terminals men none (k := k) I (Nat.lt_succ_self _) linked
  -- A direct edge needs no passage. All other ordered pairs can
  -- be routed inside the same exterior with disjoint supports.
  let D (e : I × I) := e.1 ≠ e.2 ∧ ¬ Touch G (Q e.1) (Q e.2)
  obtain ⟨U,pass,dis⟩ := disjoint_passages men none (W := Outside Q)
    (S := fun e : I × I => Near G (Q e.1)) (T := fun e => Near G (Q e.2))
    D (fun e h => links e.1 e.2 h.1 h.2)
  exact grid_of_passages Q paths apart U dis (fun i j ne far => pass (i,j) ⟨ne,far⟩)

#print axioms forbidden
#print axioms terminals
#print axioms selection
end GNRS.Grid
