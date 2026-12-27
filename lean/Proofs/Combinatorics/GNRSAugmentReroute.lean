import Proofs.Combinatorics.GNRSAugmentRerouteTrack
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# A disjoint arm for a majority-equivalent linkage

This is KTW, `secSpaths.tex`, `lem:Spaths1`, with the arm disjoint
from the **rerouted** family, as used in `lem:augmentleap`. Disjointness
from the original family would fail for a single path crossing three
arms. We preserve the major class separately at each index, which also
preserves any given pairwise distinctness of those classes.

Minimize the sum of costs of the paths, using the original arms for
the cost of every configuration. There are more starts than endpoints.
If an arm with unused start meets the minimizing linkage, a splice at
first contact strictly lowers the sum. The chosen arm is consequently
disjoint in its entirety. This proof uses no finiteness of the graph.
-/

noncomputable section
open scoped Classical
namespace GNRS.Augment
open SimpleGraph Disc

variable {V I J C : Type*} {G : SimpleGraph V} {X Y : Set V}
  {Q : I → Set V} {major minor : I → V} {A : J → Set V} {start : J → V}
  {color : V → C} {i : I} {j : J}

namespace Reroute

/-- Only paths belonging to the same index and the fixed family of
arms may supply vertices to a replacement. -/
structure Family (G : SimpleGraph V) (X : Set V) (Q : I → Set V)
    (major : I → V) (A : J → Set V) (color : V → C) where
  t : ∀ i, Track G X color (color (major i)) (Q i ∪ ⋃ j, A j)
  apart : Pairwise fun i j => Disjoint (nodes (t i).path) (nodes (t j).path)

lemma available (P : Pairs G X Q major minor) (A : J → Set V)
    (color : V → C) (diff : ∀ i, color (major i) ≠ color (minor i)) :
    Nonempty (Family G X Q major A color) := by
  choose t sub using initial P A color diff
  exact ⟨t,fun i j ne => (P.disjoint ne).mono (sub i) (sub j)⟩

namespace Family
variable (D : Family G X Q major A color)

/-- The currently occupied vertices, including all endpoints. -/
def used := ⋃ i, nodes (D.t i).path

lemma occupied (i : I) : nodes (D.t i).path ⊆ D.used := Set.subset_iUnion (fun k => nodes (D.t k).path) i

/-- The terminal set sees precisely the two named ends of each path. -/
lemma pairs : Pairs G X (fun i => nodes (D.t i).path) (fun i => (D.t i).a)
    (fun i => (D.t i).b) :=
  ⟨fun i => (D.t i).line.conn,fun i => (D.t i).ends,D.apart⟩

variable [Fintype I]

/-- Use natural numbers so a minimum exists even in an infinite graph. -/
def total := ∑ i, cost A (D.t i).path


/-- Assigning each occupied arm start its endpoint slot would
inject the arms into two copies of the linkage's index set. -/
lemma unused [Fintype J] (R : Arms G X Y A start)
    (size : 2 * Fintype.card I < Fintype.card J) : ∃ j, start j ∉ D.used := by
  by_contra! full
  let f : I ⊕ I → V := Sum.elim (fun i => (D.t i).a) (fun i => (D.t i).b)
  have slot (j : J) : ∃ k, start j = f k := by
    obtain ⟨i,h⟩ := Set.mem_iUnion.mp (full j)
    rcases D.pairs.terminal h (R.start_in j) with h|h
    · exact ⟨.inl i,h⟩
    exact ⟨.inr i,h⟩
  choose g hg using slot
  have inj : Function.Injective g :=
    fun i j e => R.injective ((hg i).trans ((congrArg f e).trans (hg j).symm))
  have bound := Fintype.card_le_of_injective g inj
  rw [Fintype.card_sum] at bound
  omega

/-- A single cheaper track, disjoint from all other tracks, lowers
the total. All indices retain their distinguished color. -/
lemma replace (w : Track G X color (color (major i)) (Q i ∪ ⋃ j, A j))
    (away : ∀ k, i ≠ k → Disjoint (nodes w.path) (nodes (D.t k).path))
    (cheap : cost A w.path < cost A (D.t i).path) :
    ∃ E : Family G X Q major A color, E.total < D.total := by
  let f := Function.update D.t i w
  have self : f i = w := Function.update_self ..
  have same (j : I) (h : j ≠ i) : f j = D.t j := Function.update_of_ne h ..
  refine ⟨⟨f,?_⟩,?_⟩
  · intro k l ne
    by_cases hk : k = i
    · subst k
      rw [self,same l ne.symm]
      exact away l ne
    by_cases hl : l = i
    · subst l
      rw [self,same k hk]
      exact (away k (Ne.symm hk)).symm
    rw [same k hk,same l hl]
    exact D.apart ne
  change (∑ k, cost A (f k).path) < ∑ k, cost A (D.t k).path
  apply Finset.sum_lt_sum _ ⟨i,Finset.mem_univ _,by rwa [self]⟩
  intro k _
  by_cases hk : k = i
  · subst k
    rw [self]
    exact cheap.le
  rw [same k hk]


/-- Every unused start in a minimizing linkage belongs to an arm
disjoint from that linkage. This works also for singleton arms. -/
lemma avoids (R : Arms G X Y A start)
    (least : ∀ E : Family G X Q major A color, D.total ≤ E.total)
    (unused : start j ∉ D.used) : Disjoint (A j) D.used := by
  by_contra bad
  obtain ⟨z,L,hz,tail,inside,free⟩ :=
    contact (R.conn j) (R.start_mem j) (Set.not_disjoint_iff.mp bad)
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hz
  have allowed : A j ⊆ Q i ∪ ⋃ k, A k :=
    fun _ h => .inr (Set.mem_iUnion.mpr ⟨j,h⟩)
  obtain ⟨w,sub,cheap⟩ := (D.t i).improve R allowed (fun h => unused (D.occupied i h))
    hi tail inside (free.mono_left (D.occupied i))
  have away (k : I) (ne : i ≠ k) : Disjoint (nodes w.path) (nodes (D.t k).path) :=
    (Set.disjoint_union_left.mpr
      ⟨D.apart ne,free.symm.mono_right (D.occupied k)⟩).mono_left sub
  obtain ⟨E,lt⟩ := D.replace w away cheap
  exact lt.not_ge (least E)

end Family
end Reroute

/-- KTW's diverse rerouting lemma for a partition specified by colors.
The surviving arm belongs to the original family. Its start and its
witness in Y are both retained. -/
theorem reroute [Fintype I] [Fintype J]
    (P : Pairs G X Q major minor) (R : Arms G X Y A start)
    (size : 2 * Fintype.card I < Fintype.card J)
    (color : V → C) (diff : ∀ i, color (major i) ≠ color (minor i)) :
    ∃ (Q' : I → Set V) (a b : I → V) (j : J), Pairs G X Q' a b ∧
      (∀ i, color (a i) = color (major i)) ∧ (∀ i, color (a i) ≠ color (b i)) ∧
      (∀ i, Q' i ⊆ Q i ∪ ⋃ k, A k) ∧ ∀ i, Disjoint (Q' i) (A j) := by
  let _ := Reroute.available P A color diff
  obtain ⟨D,least⟩ := Reroute.minimize (fun E : Reroute.Family G X Q major A color => E.total)
  obtain ⟨j,hj⟩ := D.unused R size
  exact ⟨_,_,_,j,D.pairs,fun i => (D.t i).fixed,fun i => (D.t i).diff,
    fun i => (D.t i).sub,fun i => (D.avoids R least hj).symm.mono_left (D.occupied i)⟩

#print axioms Reroute.available
#print axioms Reroute.Family.occupied
#print axioms Reroute.Family.pairs
#print axioms Reroute.Family.unused
#print axioms Reroute.Family.replace
#print axioms Reroute.Family.avoids
#print axioms reroute

end GNRS.Augment
