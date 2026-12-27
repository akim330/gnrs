import Proofs.Combinatorics.GNRSDepthLeast
import Proofs.Combinatorics.GNRSGridInterfaces

/-!
# Depth bounds along an ordered rim

Use vertex Menger only at the internal cuts of the rim. At the
two ends choose empty open sides so every vertex must enter a
bag, even if it has no connection to the rim. The nested choice
is made afterward, once for the entire sequence.
-/

noncomputable section
open scoped Classical
namespace GNRS.Depth
open SimpleGraph Grid

universe u
variable {V : Type u} {G : SimpleGraph V} {A B C D S T X Y : Set V}
  {n k t r : ℕ} {rim : Fin n → V}


/-- At each proper cut of the order there are fewer than `k`
disjoint paths from the prefix to the suffix. -/
def Bounded (G : SimpleGraph V) (rim : Fin n → V) (k : ℕ) :=
  ∀ t : ℕ, 0 < t → t < n →
    ¬ Linkage G (rim '' {i | i.val < t}) (rim '' {i | t ≤ i.val}) k

/-- Separation form, independent of the route to vertex Menger. -/
def Separable (G : SimpleGraph V) (rim : Fin n → V) (k : ℕ) :=
  ∀ t : ℕ, 0 < t → t < n →
    ∃ A B, Fits G (rim '' {i | i.val < t}) (rim '' {i | t ≤ i.val}) A B ∧
      (A ∩ B).ncard < k

theorem Bounded.separable [Fintype V] (h : Bounded G rim k) (menger : Menger.{u}) :
    Separable G rim k := by
  intro t pos small
  by_contra! bad
  apply h t pos small
  apply menger
  intro A B sep left right
  exact bad A B ⟨sep,left,right⟩

/-- Demand the entire vertex set on the left at the end. -/
def prior (rim : Fin n → V) (t : ℕ) : Set V :=
  if n ≤ t then Set.univ else rim '' {i | i.val < t}

/-- Demand the entire vertex set on the right at the start. -/
def later (rim : Fin n → V) (t : ℕ) : Set V :=
  if t = 0 then Set.univ else rim '' {i | t ≤ i.val}

theorem endpoints (rim : Fin n → V) (hn : 0 < n) :
    Fits G (prior rim 0) (later rim 0) ∅ Set.univ := by
  refine ⟨⟨Set.empty_union _,by simp⟩,?_,Set.subset_univ _⟩
  simp [prior,hn.not_ge]

theorem finish (rim : Fin n → V) (hn : 0 < n) (h : n ≤ t) :
    Fits G (prior rim t) (later rim t) Set.univ ∅ := by
  refine ⟨⟨Set.union_empty _,by simp⟩,Set.subset_univ _,?_⟩
  -- This case is only used for a nonempty rim.
  unfold later
  split
  · rename_i ht
    omega
  rintro _ ⟨i,hi,rfl⟩
  exact ((h.trans hi).not_gt i.isLt).elim

theorem prefix_grows (rim : Fin n → V) (h : t ≤ r) : prior rim t ⊆ prior rim r := by
  by_cases hr : n ≤ r
  · rw [prior,prior,ite_eq_left hr]
    exact Set.subset_univ _
  rw [prior,prior,ite_eq_right (show ¬ n ≤ t from fun e => hr (e.trans h)),ite_eq_right hr]
  exact Set.image_mono fun _ hi => lt_of_lt_of_le hi h

theorem suffix_shrinks (rim : Fin n → V) (h : t ≤ r) : later rim r ⊆ later rim t := by
  by_cases ht : t = 0
  · rw [later,later,ite_eq_left ht]
    exact Set.subset_univ _
  rw [later,later,ite_eq_right (show r ≠ 0 by omega),ite_eq_right ht]
  exact Set.image_mono fun _ hi => h.trans hi

theorem Separable.all (h : Separable G rim k) (hn : 0 < n) (hk : 0 < k) (t : ℕ) :
    ∃ A B, Fits G (prior rim t) (later rim t) A B ∧ (A ∩ B).ncard < k := by
  by_cases start : t = 0
  · subst t
    exact ⟨_,_,endpoints rim hn,by simpa using hk⟩
  by_cases last : n ≤ t
  · exact ⟨_,_,finish rim hn last,by simpa using hk⟩
  rw [prior,later,ite_eq_right last,ite_eq_right start]
  exact h t (Nat.pos_of_ne_zero start) (lt_of_not_ge last)

#print axioms Bounded
#print axioms Separable
#print axioms Bounded.separable
#print axioms prior
#print axioms later
#print axioms endpoints
#print axioms finish
#print axioms prefix_grows
#print axioms suffix_shrinks
#print axioms Separable.all

end GNRS.Depth
