import Proofs.Combinatorics.GNRSAssemblyTree
import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# Rooted decompositions of subregions

For the unweighted decomposition problem we must be able to recurse
inside many subregions and then attach their trees. Keep all the bags
and graphs on the original ambient type so that an adhesion has the
same elements on both sides. The natural numbers below `size` are
the actual indices. The conversion to `Assembly.Pieces` at the end
uses the induced piece graph on each bag.

Every piece can be required to satisfy any fixed predicate `Good`.
In particular we can require small bags or boundedly many exceptions
with the completion property of the graph structure problem.
-/

noncomputable section
namespace GNRS.Structure
open SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {W X B : Set V} {k : ℕ}
  {Good : Set V → SimpleGraph V → Prop}

/-- The interface of a nonroot bag, tested in the two actual
piece graphs, including edges later deleted from the host. -/
structure Joint (k : ℕ) (A B : Set V) (H K : SimpleGraph V) : Prop where
  meets : (A ∩ B).Nonempty
  small : (A ∩ B).ncard ≤ k
  left : H.IsClique (A ∩ B)
  right : K.IsClique (A ∩ B)

/-- A rooted decomposition covering exactly `W`. The graph field
outside its own bag is immaterial. -/
structure Tree (G : SimpleGraph V) (W : Set V) (k : ℕ)
    (Good : Set V → SimpleGraph V → Prop) where
  size : ℕ
  pos : 0 < size
  bag : ℕ → Set V
  graph : ℕ → SimpleGraph V
  parent : ℕ → ℕ
  earlier : ∀ i, i < size → 0 < i → parent i < i
  inside : ∀ i, i < size → bag i ⊆ W
  cover : ∀ x ∈ W, ∃ i < size, x ∈ bag i
  running : ∀ i j, i < size → j < i → ∀ x, x ∈ bag i → x ∈ bag j → x ∈ bag (parent i)
  edge : ∀ x ∈ W, ∀ y ∈ W, G.Adj x y →
    ∃ i < size, x ∈ bag i ∧ y ∈ bag i ∧ (graph i).Adj x y
  good : ∀ i, i < size → Good (bag i) (graph i)
  joint : ∀ i, i < size → 0 < i → Joint k (bag i) (bag (parent i)) (graph i) (graph (parent i))

namespace Tree

/-- Attachments in the recursion prescribe a clique in the root
bag. The initial request can be empty. -/
def Accepts (T : Tree G W k Good) (X : Set V) : Prop :=
  X ⊆ T.bag 0 ∧ (T.graph 0).IsClique X

/-- A single piece recording all original edges on the bag. -/
def one (H : SimpleGraph V) (good : Good B H)
    (covers : ∀ x ∈ B, ∀ y ∈ B, G.Adj x y → H.Adj x y) :
    Tree G B k Good where
  size := 1
  pos := Nat.zero_lt_one
  bag := fun _ => B
  graph := fun _ => H
  parent := fun _ => 0
  earlier := fun _ _ hi => hi
  inside := fun _ _ => Set.Subset.rfl
  cover := fun _ h => ⟨0,Nat.zero_lt_one,h⟩
  running := fun _ _ _ _ _ h _ => h
  edge := fun x hx y hy e => ⟨0,Nat.zero_lt_one,hx,hy,covers x hx y hy e⟩
  good := fun _ _ => good
  joint := by intro i hi h; omega

variable (T : Tree G Set.univ k Good)

/-- Convert an ambient tree into the exact indexed decomposition
used for metric assembly. The value of the parent at zero is zero. -/
def decomposition : Assembly.Decomposition G (T.size-1) where
  bag i := T.bag i
  parent i := if h : 0 < i.val then
      ⟨T.parent i,lt_trans (T.earlier i (by have := T.pos; omega) h) i.isLt⟩
    else 0
  earlier := by
    intro i hi
    have hi' : 0 < i.val := Nat.pos_of_ne_zero (fun h => hi (Fin.ext h))
    rw [dite_eq_left hi']
    exact T.earlier i (by have := T.pos; omega) hi'
  running := by
    intro i j x hj hx hy
    have hi' : 0 < i.val := lt_of_le_of_lt (Nat.zero_le _) hj
    rw [dite_eq_left hi']
    exact T.running i j (by have := T.pos; omega) hj x hx hy
  cover x := by
    obtain ⟨i,hi,hx⟩ := T.cover x (Set.mem_univ _)
    exact ⟨⟨i,by omega⟩,hx⟩
  edge := by
    intro x y e
    obtain ⟨i,hi,hx,hy,_⟩ := T.edge x (Set.mem_univ _) y (Set.mem_univ _) e
    exact ⟨⟨i,by omega⟩,hx,hy⟩

lemma valid (i : Fin (T.size-1+1)) : i.val < T.size := by
  have := T.pos
  omega

lemma parent_eq (i : Fin (T.size-1+1)) (hi : i ≠ 0) :
    (T.decomposition.parent i).val = T.parent i := by
  have h : 0 < i.val := Nat.pos_of_ne_zero (fun e => hi (Fin.ext e))
  simp only [decomposition,dite_eq_left h]

/-- The old interface is unchanged on passage to finite indices. -/
lemma input_eq (i : Fin (T.size-1+1)) (hi : i ≠ 0) :
    T.decomposition.input i = T.bag i ∩ T.bag (T.parent i) := by
  rw [Assembly.Decomposition.input,ite_eq_right hi]
  change T.bag i ∩ T.bag (T.decomposition.parent i) = _
  rw [T.parent_eq i hi]

lemma joint_at (i : Fin (T.size-1+1)) (hi : i ≠ 0) :
    Joint k (T.bag i) (T.bag (T.parent i)) (T.graph i) (T.graph (T.parent i)) :=
  T.joint i (T.valid i) (Nat.pos_of_ne_zero (fun e => hi (Fin.ext e)))

/-- The very same choices also witness all the piece conditions of
assembly. In particular every adhesion is nonempty on nonroot edges. -/
def pieces : Assembly.Pieces T.decomposition k where
  piece i := (T.graph i).induce (T.bag i)
  carries := by
    intro x y e
    obtain ⟨i,hi,hx,hy,adj⟩ := T.edge x (Set.mem_univ _) y (Set.mem_univ _) e
    exact ⟨⟨i,by omega⟩,hx,hy,adj⟩
  meets i hi := by rw [T.input_eq i hi]; exact (T.joint_at i hi).meets
  small i := by
    by_cases hi : i = 0
    · simp [Assembly.Decomposition.input,hi]
    rw [T.input_eq i hi]
    exact (T.joint_at i hi).small
  clique := by
    intro i hi j hj x y hx hy ne
    rw [T.input_eq i hi] at hx hy
    change (T.graph j).Adj x.val y.val
    have diff : x.val ≠ y.val := fun h => ne (Subtype.ext h)
    rcases hj with h | h
    · subst j
      exact (T.joint_at i hi).left hx hy diff
    · rw [show T.graph j.val = T.graph (T.parent i) from
        congrArg T.graph ((congrArg Fin.val h).trans (T.parent_eq i hi))]
      exact (T.joint_at i hi).right hx hy diff

/-- Preserve the piece predicate when forgetting the auxiliary data. -/
lemma piece_good (i : Fin (T.size-1+1)) :
    Good (T.decomposition.bag i) (T.graph i) := T.good i (T.valid i)

#print axioms Joint
#print axioms Tree
#print axioms Accepts
#print axioms one
#print axioms decomposition
#print axioms valid
#print axioms parent_eq
#print axioms input_eq
#print axioms joint_at
#print axioms pieces
#print axioms piece_good

end Tree
end GNRS.Structure
