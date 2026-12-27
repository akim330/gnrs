import Proofs.Combinatorics.GNRSGridAvoid
import Proofs.Combinatorics.GNRSGridThin

/-!
# Choosing mutually disjoint passages for a finite family of demands

Assume no spanning subgraph contains a tight array. Consider the
paths in one large bundle as columns. Reroute each other demand
separately, keeping the columns. For each such demand, only a
bounded number of columns can hit many paths. Reserve one column
outside the union of these exceptional sets. The remaining demands
now have enough paths in the complement to repeat the construction.
-/

namespace GNRS.Grid
open SimpleGraph Finset
open scoped Classical
universe u
variable {V : Type u} {I : Type*} {G : SimpleGraph V} {W : Set V} {S T : I → Set V}
  {k m r d b : ℕ}

/-- A sufficient number of alternatives for each of `m` demands.
The first term pays for lost paths, the second for columns that
cannot be reserved. No quantitative estimate is needed. -/
def need (r d : ℕ) : ℕ → ℕ
  | 0 => 1
  | m+1 => let t := need r d m + r
           t + m * bad d t + 1

variable [Fintype V] (men : Menger.{u}) (none : ∀ H ≤ G, ¬ TightArray H r d)

include men none in
/-- Reserve a single path for `i`, avoiding heavy use by any of
the remaining bundles. The remaining demands need only admit their
own bundles in the complement. They may still intersect each other. -/
private lemma reserve (i : I) (s : Finset I) (count : s.card ≤ m)
    (first : Bundle G W (S i) (T i) b) (many : m * bad d (k + r) < b)
    (rest : ∀ j ∈ s, Bundle G W (S j) (T j) (k + r)) :
    ∃ C, Passage G W (S i) (T i) C ∧ ∀ j ∈ s, Bundle G (W \ C) (S j) (T j) k := by
  obtain ⟨Q,path,apart⟩ := first
  -- Record only the exceptional columns and the consequence for
  -- each other column, so that the rerouted paths can vary with j.
  have choices (j : I) (hj : j ∈ s) :
      ∃ E : Finset (Fin b), E.card ≤ bad d (k+r) ∧
        ∀ q ∉ E, Bundle G (W \ Q q) (S j) (T j) k := by
    obtain ⟨P,pass,dis,small⟩ := avoid men none Q (fun a => (path a).pathSet)
      apart (fun a => (path a).1) (rest j hj)
    refine ⟨_,small,fun q hq => miss_one P pass dis (Q q) ?_⟩
    exact le_of_not_gt fun h => hq (mem_filter.mpr ⟨mem_univ q,h.le⟩)
  choose! E few ok using choices
  have bound := (card_biUnion_le_card_mul s E _ few).trans (Nat.mul_le_mul_right _ count)
  have smaller : (s.biUnion E).card < (univ : Finset (Fin b)).card := by
    rw [card_univ, Fintype.card_fin]
    exact bound.trans_lt many
  obtain ⟨q,_,hq⟩ := exists_mem_notMem_of_card_lt_card smaller
  exact ⟨Q q,path q,fun j hj => ok j hj q fun h => hq (mem_biUnion.mpr ⟨j,hj,h⟩)⟩

/-- One passage per active demand, with disjointness across
different demands. Inactive indices can have empty support. -/
private def Served (G : SimpleGraph V) (W : Set V) (S T : I → Set V) (s : Finset I) : Prop :=
  ∃ U : I → Set V, (∀ j ∈ s, Passage G W (S j) (T j) (U j)) ∧
    (∀ j, U j ⊆ W) ∧ ∀ i j, i ≠ j → Disjoint (U i) (U j)

omit [Fintype V] in
/-- Insert the reserved passage after routing all other demands
in its complement. -/
private lemma restore [DecidableEq I] {i : I} {s : Finset I} {C : Set V}
    (path : Passage G W (S i) (T i) C) (served : Served G (W \ C) S T (s.erase i)) :
    Served G W S T s := by
  obtain ⟨U,pass,sub,apart⟩ := served
  have dis (j : I) : Disjoint (U j) C :=
    Disjoint.mono_left (sub j) Set.disjoint_sdiff_left
  refine ⟨Function.update U i C,?_,?_,?_⟩
  · intro j hj
    by_cases ji : j = i
    · subst j
      rwa [Function.update_self]
    rw [Function.update_of_ne ji]
    exact (pass j (mem_erase.mpr ⟨ji,hj⟩)).mono Set.sdiff_subset
  · intro j
    by_cases ji : j = i
    · rw [ji,Function.update_self]
      exact path.1
    rw [Function.update_of_ne ji]
    exact (sub j).trans Set.sdiff_subset
  · intro j l ne
    by_cases ji : j = i
    · subst j
      rw [Function.update_self,Function.update_of_ne ne.symm]
      exact (dis l).symm
    rw [Function.update_of_ne ji]
    by_cases li : l = i
    · rw [li,Function.update_self]
      exact dis j
    rw [Function.update_of_ne li]
    exact apart j l ne

include men none in
/-- Route a finite collection by induction on a bound on the number
of demands. The ambient set shrinks, while the ambient graph and
the excluded array parameters stay fixed. -/
private lemma serve (s : Finset I) (count : s.card ≤ m)
    (link : ∀ j ∈ s, Bundle G W (S j) (T j) (need r d m)) : Served G W S T s := by
  classical
  induction m generalizing s W with
  | zero =>
    have eq := card_eq_zero.mp (Nat.eq_zero_of_le_zero count)
    subst s
    exact ⟨fun _ => ∅, by simp, fun _ => Set.empty_subset _,fun _ _ _ => Set.disjoint_empty _⟩
  | succ m ih =>
    rcases s.eq_empty_or_nonempty with rfl | ⟨i,hi⟩
    · exact ⟨fun _ => ∅, by simp, fun _ => Set.empty_subset _,fun _ _ _ => Set.disjoint_empty _⟩
    have smaller : (s.erase i).card ≤ m := by
      rw [card_erase_of_mem hi]
      omega
    have room : need r d m + r ≤ need r d (m+1) := by rw [need]; omega
    have many : m * bad d (need r d m + r) < need r d (m+1) := by rw [need]; omega
    obtain ⟨C,path,rest⟩ := reserve men none i _ smaller (link i hi) many
      (fun j hj => (link j (mem_of_mem_erase hj)).thin room)
    exact restore path (ih _ smaller rest)

include men none in
/-- Only active demands require a passage. All chosen sets are
pairwise disjoint, including at their endpoints. -/
theorem disjoint_passages [Fintype I] (D : I → Prop)
    (link : ∀ j, D j → Bundle G W (S j) (T j) (need r d (Fintype.card I))) :
    ∃ U : I → Set V, (∀ j, D j → Passage G W (S j) (T j) (U j)) ∧
      ∀ i j, i ≠ j → Disjoint (U i) (U j) := by
  let s := univ.filter D
  obtain ⟨U,pass,_,apart⟩ := serve men none (S := S) (T := T) s (card_le_univ s)
    (fun j hj => link j (mem_filter.mp hj).2)
  exact ⟨U,fun j dj => pass j (mem_filter.mpr ⟨mem_univ _,dj⟩),apart⟩

#print axioms need
#print axioms reserve
#print axioms Served
#print axioms restore
#print axioms serve
#print axioms disjoint_passages
end GNRS.Grid
