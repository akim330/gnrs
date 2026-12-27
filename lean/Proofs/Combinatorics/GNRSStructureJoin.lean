import Proofs.Combinatorics.GNRSStructureTree

/-!
# Attaching a rooted decomposition

The ambient vertex sets may intersect only on the two root bags.
That intersection is a clique on both sides. The right root is
placed immediately after the last left index. For a vertex joining
two bags on different sides, its occurrence at the right root
lets the right-hand running intersection condition apply.
-/

noncomputable section
namespace GNRS.Structure.Tree
open SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {W Y : Set V} {k : ℕ}
  {Good : Set V → SimpleGraph V → Prop}
  (S : Tree G W k Good) (T : Tree G Y k Good)

/-- All information about the seam between the two subregions. -/
structure Seam : Prop where
  left : S.Accepts (W ∩ Y)
  right : T.Accepts (W ∩ Y)
  meets : (W ∩ Y).Nonempty
  small : (W ∩ Y).ncard ≤ k
  cover : ∀ x ∈ W ∪ Y, ∀ y ∈ W ∪ Y, G.Adj x y →
    (x ∈ W ∧ y ∈ W) ∨ (x ∈ Y ∧ y ∈ Y)

variable {S T} (h : Seam S T)

include h in
lemma roots : Joint k (T.bag 0) (S.bag 0) (T.graph 0) (S.graph 0) := by
  have e : T.bag 0 ∩ S.bag 0 = W ∩ Y := by
    ext x
    exact ⟨fun hx => ⟨S.inside 0 S.pos hx.2,T.inside 0 T.pos hx.1⟩,
      fun hx => ⟨h.right.1 hx,h.left.1 hx⟩⟩
  constructor
  · rw [e]; exact h.meets
  · rw [e]; exact h.small
  · rw [e]; exact h.right.2
  · rw [e]; exact h.left.2

/-- Number the indices by concatenation, attaching the second
root at zero and leaving all earlier bags unchanged. -/
def attach (h : Seam S T) : Tree G (W ∪ Y) k Good where
  size := S.size + T.size
  pos := Nat.add_pos_left S.pos _
  bag i := if i < S.size then S.bag i else T.bag (i-S.size)
  graph i := if i < S.size then S.graph i else T.graph (i-S.size)
  parent i := if i < S.size then S.parent i else
    if i = S.size then 0 else S.size + T.parent (i-S.size)
  earlier := by
    intro i hi hpos
    split
    · exact S.earlier _ ‹_› hpos
    split
    · exact hpos
    have := T.earlier (i-S.size) (by omega) (by omega)
    omega
  inside := by
    intro i hi
    split
    · exact (S.inside i ‹_›).trans Set.subset_union_left
    · exact (T.inside _ (by omega)).trans Set.subset_union_right
  cover := by
    rintro x (hx|hx)
    · obtain ⟨i,hi,hx⟩ := S.cover x hx
      exact ⟨i,by omega,by rw [ite_eq_left hi]; exact hx⟩
    · obtain ⟨i,hi,hx⟩ := T.cover x hx
      exact ⟨S.size + i,by omega,by simpa using hx⟩
  running := by
    intro i j hi hj x hx hy
    by_cases li : i < S.size
    · have lj : j < S.size := hj.trans li
      have lp := (S.earlier i li (by omega)).trans li
      rw [ite_eq_left li] at hx
      rw [ite_eq_left lj] at hy
      rw [ite_eq_left li,ite_eq_left lp]
      exact S.running i j li hj x hx hy
    rw [ite_eq_right li] at hx ⊢
    by_cases eq : i = S.size
    · subst i
      rw [Nat.sub_self] at hx
      rw [ite_eq_left hj] at hy
      rw [ite_eq_left rfl,ite_eq_left S.pos]
      exact h.left.1 ⟨S.inside _ hj hy,T.inside _ T.pos hx⟩
    rw [ite_eq_right eq,ite_eq_right (by omega : ¬ S.size + T.parent (i-S.size) < S.size),
      Nat.add_sub_cancel_left]
    by_cases lj : j < S.size
    · rw [ite_eq_left lj] at hy
      have h0 := h.right.1 (show x ∈ W ∩ Y from
        ⟨S.inside j lj hy,T.inside (i-S.size) (by omega) hx⟩)
      exact T.running _ 0 (by omega) (by omega) x hx h0
    · rw [ite_eq_right lj] at hy
      exact T.running _ (j-S.size) (by omega) (by omega) x hx hy
  edge := by
    intro x hx y hy e
    rcases h.cover x hx y hy e with a | b
    · obtain ⟨i,hi,u,v,f⟩ := S.edge x a.1 y a.2 e
      refine ⟨i,by omega,?_⟩
      rw [ite_eq_left hi,ite_eq_left hi]
      exact ⟨u,v,f⟩
    · obtain ⟨i,hi,u,v,f⟩ := T.edge x b.1 y b.2 e
      refine ⟨S.size + i,by omega,?_⟩
      simpa using And.intro u (And.intro v f)
  good := by
    intro i hi
    by_cases li : i < S.size
    · rw [ite_eq_left li,ite_eq_left li]
      exact S.good _ li
    rw [ite_eq_right li,ite_eq_right li]
    exact T.good _ (by omega)
  joint := by
    intro i hi pos
    by_cases li : i < S.size
    · have lp := (S.earlier i li pos).trans li
      simp only [ite_eq_left li,ite_eq_left lp]
      exact S.joint i li pos
    by_cases eq : i = S.size
    · subst i
      simpa only [ite_eq_right li,ite_true,ite_eq_left S.pos,Nat.sub_self] using
        (show Joint k (T.bag 0) (S.bag 0) (T.graph 0) (S.graph 0) from roots h)
    have ne : ¬ S.size + T.parent (i-S.size) < S.size := by omega
    simp only [ite_eq_right li,ite_eq_right eq,ite_eq_right ne,Nat.add_sub_cancel_left]
    exact T.joint _ (by omega) (by omega)

@[simp] lemma attach_root (h : Seam S T) : (attach h).bag 0 = S.bag 0 := ite_eq_left S.pos
@[simp] lemma attach_graph (h : Seam S T) : (attach h).graph 0 = S.graph 0 := ite_eq_left S.pos

#print axioms Seam
#print axioms roots
#print axioms attach
#print axioms attach_root
#print axioms attach_graph

end GNRS.Structure.Tree
