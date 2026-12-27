module

public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Dist
public import Mathlib.Order.Preorder.Finite

/-!
# Endpoint selection for a leap pattern

In the coordinates given by the base rungs, write `t i` for the
designated end of jump `i` and `s i` for the other end. The leap
hypothesis separates the designated ends and the two ends of each
jump. It allows the other ends of many jumps to have identical ranks.

Take a maximal family with all ranks well separated and clear of both
boundaries. If it is small, each jump has some end close to one of
the chosen ranks or a boundary. Give priority to the designated end.
Only one designated end can be close to each such rank. Hence a large
class of jumps has its other ends in one short interval, and its
designated ends far from the boundaries and from the entire interval.
These are available for pairing consecutively along one bank.
-/

@[expose] public section

namespace GNRS.Chord
open Finset

/-- Two ranks per selected jump, two boundary ranks, and two possible
choices of the end near such a rank. The large class leaves room for
a choice of bank followed by pairing consecutive ends. -/
def choiceBound (N : ℕ) := (2*N+2)*2*(4*N+1)+1

variable {k w ℓ g N : ℕ} {s t : Fin k → ℕ} {I : Finset (Fin k)}

/-- The constraints to maintain while selecting original jumps.
The designated ends are already mutually separated by hypothesis. -/
private structure Packed (w g : ℕ) (s t : Fin k → ℕ) (I : Finset (Fin k)) : Prop where
  margin : ∀ i ∈ I, g ≤ s i ∧ s i + g ≤ w ∧ g ≤ t i ∧ t i + g ≤ w
  sep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → g ≤ Nat.dist (s i) (s j)
  cross : ∀ i ∈ I, ∀ j ∈ I, g ≤ Nat.dist (s i) (t j)

/-- The ranks that could obstruct insertion of another jump. -/
private def centers (w : ℕ) (s t : Fin k → ℕ) (I : Finset (Fin k)) :=
  insert 0 (insert w (I.image s ∪ I.image t))

private lemma center_count (small : I.card < N) :
    (centers w s t I).card ≤ 2*N+2 := by
  apply (card_insert_le _ _).trans
  have h := card_insert_le w (I.image s ∪ I.image t)
  have both := (card_union_le (I.image s) (I.image t)).trans
    (Nat.add_le_add card_image_le card_image_le)
  omega

private lemma margins {x : ℕ} (bound : x ≤ w)
    (clear : ∀ c ∈ centers w s t I, g ≤ Nat.dist x c) :
    g ≤ x ∧ x + g ≤ w := by
  have left := clear 0 (by simp [centers])
  have right := clear w (by simp [centers])
  rw [Nat.dist_zero_right] at left
  rw [Nat.dist_eq_sub_of_le bound] at right
  omega

/-- A jump with both ends far from the centers can be inserted. -/
private lemma extend (p : Packed w g s t I) {i : Fin k}
    (hs : s i ≤ w) (ht : t i ≤ w) (jump : g ≤ Nat.dist (s i) (t i))
    (left : ∀ c ∈ centers w s t I, g ≤ Nat.dist (s i) c)
    (right : ∀ c ∈ centers w s t I, g ≤ Nat.dist (t i) c) :
    Packed w g s t (insert i I) := by
  have smem (j) (hj : j ∈ I) : s j ∈ centers w s t I :=
    mem_insert_of_mem (mem_insert_of_mem (mem_union_left _ (mem_image_of_mem _ hj)))
  have tmem (j) (hj : j ∈ I) : t j ∈ centers w s t I :=
    mem_insert_of_mem (mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ hj)))
  constructor
  · intro j hj
    rcases mem_insert.mp hj with rfl | hj
    · obtain ⟨a,b⟩ := margins hs left
      exact ⟨a,b,margins ht right⟩
    exact p.margin j hj
  · intro a ha b hb ne
    rcases mem_insert.mp ha with rfl | aa <;> rcases mem_insert.mp hb with rfl | bb
    · exact (ne rfl).elim
    · exact left _ (smem b bb)
    · rw [Nat.dist_comm]
      exact left _ (smem a aa)
    · exact p.sep a aa b bb ne
  · intro a ha b hb
    rcases mem_insert.mp ha with rfl | aa <;> rcases mem_insert.mp hb with rfl | bb
    · exact jump
    · exact left _ (tmem b bb)
    · rw [Nat.dist_comm]
      exact right _ (smem a aa)
    · exact p.cross a aa b bb

/-- First try to color a jump by a center near its designated end.
If none exists, the designated end has both margins, and maximality
forces a center near the other end. This also colors the selected jumps. -/
private lemma color (maximal : Maximal (Packed w g s t) I) (pos : 0 < g) (i : Fin k)
    (hs : s i ≤ w) (ht : t i ≤ w) (jump : g ≤ Nat.dist (s i) (t i)) :
    ∃ p : ℕ × Bool, p.1 ∈ centers w s t I ∧
      if p.2 then Nat.dist (t i) p.1 < g
      else Nat.dist (s i) p.1 < g ∧ g ≤ t i ∧ t i + g ≤ w := by
  by_cases near : ∃ c ∈ centers w s t I, Nat.dist (t i) c < g
  · obtain ⟨c,hc,h⟩ := near
    exact ⟨(c,true),hc,h⟩
  push Not at near
  by_cases close : ∃ c ∈ centers w s t I, Nat.dist (s i) c < g
  · obtain ⟨c,hc,h⟩ := close
    exact ⟨(c,false),hc,h,margins ht near⟩
  push Not at close
  have sub : insert i I ⊆ I := maximal.le_of_ge
    (extend maximal.1 hs ht jump close near) (subset_insert _ _)
  have mem : t i ∈ centers w s t I := mem_insert_of_mem
    (mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ (sub (mem_insert_self _ _)))))
  have impossible := near _ mem
  rw [Nat.dist_self] at impossible
  exact (pos.not_ge impossible).elim

/-- A repeated color must refer to the unmarked end. The designated
ends of distinct jumps cannot both be close to the same center. -/
private lemma crowded (maximal : Maximal (Packed w g s t) I) (small : I.card < N)
    (hs : ∀ i, s i ≤ w) (ht : ∀ i, t i ≤ w)
    (jump : ∀ i, ℓ ≤ Nat.dist (s i) (t i))
    (separate : ∀ i j, i ≠ j → ℓ ≤ Nat.dist (t i) (t j))
    (pos : 0 < g) (gap : 4*g ≤ ℓ) (many : choiceBound N ≤ k) :
    ∃ (c : ℕ) (J : Finset (Fin k)), 4*N+1 < #J ∧
      ∀ i ∈ J, Nat.dist (s i) c < g ∧ g ≤ t i ∧ t i + g ≤ w := by
  choose f member spec using fun i => color maximal pos i (hs i) (ht i)
    ((show g ≤ ℓ by omega).trans (jump i))
  let D := centers w s t I ×ˢ (univ : Finset Bool)
  have big : #D * (4*N+1) < #(univ : Finset (Fin k)) := by
    rw [card_product,card_univ,Fintype.card_bool,card_univ,Fintype.card_fin]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right 2 (center_count small)))
      (Nat.lt_of_succ_le many)
  have maps (i) (_ : i ∈ univ) : f i ∈ D := mem_product.mpr ⟨member i,mem_univ _⟩
  obtain ⟨⟨c,b⟩,_,large⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to maps big
  let J := univ.filter fun i => f i = (c,b)
  have atColor (i) (hi : i ∈ J) :
      if b then Nat.dist (t i) c < g
      else Nat.dist (s i) c < g ∧ g ≤ t i ∧ t i + g ≤ w := by
    have h := spec i
    rw [(mem_filter.mp hi).2] at h
    exact h
  cases b
  · exact ⟨c,J,large,atColor⟩
  have one : #J ≤ 1 := by
    refine card_le_one.mpr ?_
    intro i hi j hj
    by_contra ne
    have a : Nat.dist (t i) c < g := atColor i hi
    have b : Nat.dist (t j) c < g := atColor j hj
    rw [Nat.dist_comm] at b
    have := (separate i j ne).trans (Nat.dist.triangle_inequality (t i) c (t j))
    omega
  exact ((show 1 < #J from lt_of_le_of_lt (by omega : 1 ≤ 4*N+1) large).not_ge one).elim

/-- Select either `N` original jumps with both ends spaced, or at
least `4*N` jumps whose undesignated ends are confined to a short
interval. In the second case the designated ends are clear of the
entire interval. The hypotheses impose no separation on the
undesignated ends of distinct jumps. -/
theorem choose_jumps {k w ℓ g N : ℕ} (s t : Fin k → ℕ)
    (hs : ∀ i, s i ≤ w) (ht : ∀ i, t i ≤ w)
    (jump : ∀ i, ℓ ≤ Nat.dist (s i) (t i))
    (separate : ∀ i j, i ≠ j → ℓ ≤ Nat.dist (t i) (t j))
    (pos : 0 < g) (gap : 4*g ≤ ℓ) (many : choiceBound N ≤ k) :
    (∃ f : Fin N → Fin k, Function.Injective f ∧
      (∀ i, g ≤ s (f i) ∧ s (f i) + g ≤ w ∧ g ≤ t (f i) ∧ t (f i) + g ≤ w) ∧
      (∀ i j, i ≠ j → g ≤ Nat.dist (s (f i)) (s (f j))) ∧
      (∀ i j, i ≠ j → g ≤ Nat.dist (t (f i)) (t (f j))) ∧
      ∀ i j, g ≤ Nat.dist (s (f i)) (t (f j))) ∨
    ∃ (L R : ℕ) (I : Finset (Fin k)), L ≤ R ∧ R ≤ w ∧ R ≤ L + 2*g ∧ 4*N ≤ I.card ∧
      ∀ i ∈ I, L ≤ s i ∧ s i ≤ R ∧ g ≤ t i ∧ t i + g ≤ w ∧
        (t i + g ≤ L ∨ R + g ≤ t i) := by
  have empty : Packed w g s t ∅ := by constructor <;> simp
  obtain ⟨I,maximal⟩ := exists_maximal_of_wellFoundedGT (Packed w g s t) ⟨∅,empty⟩
  rcases le_or_gt N I.card with large | small
  · let f := I.orderEmbOfCardLe large
    have mem (i : Fin N) : f i ∈ I := I.orderEmbOfCardLe_mem large i
    exact Or.inl ⟨f,f.injective,fun i => maximal.1.margin _ (mem i),
      fun i j ne => maximal.1.sep _ (mem i) _ (mem j) (f.injective.ne ne),
      fun i j ne => (show g ≤ ℓ by omega).trans (separate _ _ (f.injective.ne ne)),
      fun i j => maximal.1.cross _ (mem i) _ (mem j)⟩
  right
  obtain ⟨c,J,large,hits⟩ := crowded maximal small hs ht jump separate pos gap many
  -- Clip the common rank window to the actual range of ranks.
  obtain ⟨j,hj⟩ := card_pos.mp (lt_trans (Nat.succ_pos _) large)
  have bound : c-g ≤ w := by
    have a := (hits j hj).1
    have b := hs j
    unfold Nat.dist at a
    omega
  refine ⟨c-g,min (c+g) w,J,by omega,by omega,by omega,by omega,?_⟩
  intro i hi
  obtain ⟨near,left,right⟩ := hits i hi
  have far := jump i
  have low := hs i
  unfold Nat.dist at near far
  exact ⟨by omega,by omega,left,right,by omega⟩
end GNRS.Chord
