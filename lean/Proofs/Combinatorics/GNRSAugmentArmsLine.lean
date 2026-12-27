module

public import Proofs.Combinatorics.GNRSAugmentBasic
public import Proofs.Combinatorics.GNRSAugmentRerouteCost
public import Proofs.Combinatorics.GNRSDiscLine
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Minimal disjoint arms to chosen targets

For the first step of KTW's leap augmentation lemma, orient every arm
from its fixed target back to the terminal set. This makes the end
that can move the last vertex. We minimize the total number of steps
not internal to any fixed reserve. Only the family of arms has to be
finite for this argument.
-/

@[expose] public section

namespace GNRS.Augment
open SimpleGraph Set Disc

variable {V I J : Type*} {G : SimpleGraph V} {S X Y : Set V} {A : J → Set V}
  {s y : J → V}

/-- The terminal is the start of the arm in the society. Our list
runs in the reverse direction. A singleton is allowed. -/
structure ArmLine (G : SimpleGraph V) (S X : Set V) (target : V) where
  start : V
  path : List V
  line : Line G target start path
  sub : nodes path ⊆ S
  terminal : start ∈ X
  only : ∀ v ∈ path, v ∈ X → v = start

namespace ArmLine

/-- Inside the given disjoint arms, take paths to any prescribed
targets. Passing to paths cannot create additional terminals. -/
lemma extract (R : Arms G X Y A s) (aS : ∀ j, A j ⊆ S) (hy : ∀ j, y j ∈ A j) :
    ∃ w : ∀ j, ArmLine G S X (y j), Pairwise fun i j =>
      Disjoint (nodes (w i).path) (nodes (w j).path) := by
  have each (j : J) : ∃ p : ArmLine G S X (y j), nodes p.path ⊆ A j := by
    obtain ⟨L,line,sub⟩ :=
      (Via.along (R.conn j) Subset.rfl (hy j) (R.start_mem j)).line
    exact ⟨⟨s j,L,line,sub.trans (aS j),R.start_in j,
      fun _ hv hx => R.terminal (sub hv) hx⟩,sub⟩
  choose w sub using each
  exact ⟨w,fun i j ne => (R.disjoint ne).mono (sub i) (sub j)⟩

/-- Forget the orientation to return to the connected-reserve
formulation, retaining the chosen target in each arm. -/
lemma arms (w : ∀ j, ArmLine G S X (y j))
    (apart : Pairwise fun i j => Disjoint (nodes (w i).path) (nodes (w j).path))
    (hy : ∀ j, y j ∈ Y) :
    Arms G X Y (fun j => nodes (w j).path) (fun j => (w j).start) := by
  refine ⟨fun j => (w j).line.conn,?_,fun j => ⟨y j,(w j).line.start,hy j⟩,apart⟩
  intro j
  ext v
  rw [mem_inter_iff, mem_nodes, mem_singleton_iff]
  exact ⟨fun h => (w j).only v h.1 h.2,
    fun h => h.symm ▸ And.intro (w j).line.finish (w j).terminal⟩

/-- At a minimum, replacing one arm by a cheaper path disjoint from
all the other arms is impossible. Irrelevant edges of the ambient
graph between vertices in an arm are never charged. -/
lemma least [Fintype J] (Q : I → Set V) (w : ∀ j, ArmLine G S X (y j))
    (apart : Pairwise fun i j => Disjoint (nodes (w i).path) (nodes (w j).path)) :
    ∃ f : ∀ j, ArmLine G S X (y j),
      (Pairwise fun i j => Disjoint (nodes (f i).path) (nodes (f j).path)) ∧
        ∀ j (p : ArmLine G S X (y j)),
          (∀ k, j ≠ k → Disjoint (nodes p.path) (nodes (f k).path)) →
          Reroute.cost Q (f j).path ≤ Reroute.cost Q p.path := by
  classical
  let T := {f : ∀ j, ArmLine G S X (y j) //
    Pairwise fun i j => Disjoint (nodes (f i).path) (nodes (f j).path)}
  have : Nonempty T := ⟨⟨w,apart⟩⟩
  obtain ⟨f,minimal⟩ := Reroute.minimize (fun f : T => ∑ j, Reroute.cost Q (f.val j).path)
  refine ⟨f.val,f.property,?_⟩
  intro j p fresh
  let g := Function.update f.val j p
  have here : g j = p := Function.update_self ..
  have away (k : J) (ne : k ≠ j) : g k = f.val k := Function.update_of_ne ne ..
  have legal : Pairwise fun i k => Disjoint (nodes (g i).path) (nodes (g k).path) := by
    intro i k ne
    by_cases hi : i = j
    · subst i
      rw [here,away k ne.symm]
      exact fresh k ne
    rw [away i hi]
    by_cases hk : k = j
    · subst k
      rw [here]
      exact (fresh i ne.symm).symm
    rw [away k hk]
    exact f.property ne
  by_contra! lower
  have strict : Reroute.cost Q (g j).path < Reroute.cost Q (f.val j).path := here.symm ▸ lower
  apply (minimal ⟨g,legal⟩).not_gt
  refine Finset.sum_lt_sum ?_ ⟨j,Finset.mem_univ _,strict⟩
  intro k _
  change Reroute.cost Q (g k).path ≤ Reroute.cost Q (f.val k).path
  by_cases hk : k = j
  · subst k
    exact strict.le
  rw [away k hk]

end ArmLine
end GNRS.Augment
