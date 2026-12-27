import Proofs.Combinatorics.GNRSStructureCenter
import Proofs.Combinatorics.GNRSGridTarget

/-!
# Small centers at a separation of the prescribed set

Let X be the set that must occur as a clique in the first bag.
A proper separation of order s with at least s prescribed vertices
on each closed side can be used immediately. Complete X together
with the separator. A child on the left can use at most the vertices
of X on the left and the separator. Every new separator vertex is
paid for by a prescribed vertex strictly on the right, so the
adhesion bound does not grow during the recursion.
-/

noncomputable section
namespace GNRS.Structure
open SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {W X L R C : Set V} {k : ℕ}
  {Good : Set V → SimpleGraph V → Prop}

/-- Both open sides must be nonempty to guarantee smaller children.
This is stronger than just finding a separation that certifies a
failure of well-linkedness. -/
structure Split (G : SimpleGraph V) (W X L R : Set V) : Prop where
  cover : L ∪ R = W
  apart : ∀ x ∈ L \ R, ∀ y ∈ R \ L, ¬ G.Adj x y
  left : (L \ R).Nonempty
  right : (R \ L).Nonempty
  lhs : (L ∩ R).ncard ≤ (X ∩ L).ncard
  rhs : (L ∩ R).ncard ≤ (X ∩ R).ncard

namespace Split

theorem flip (s : Split G W X L R) : Split G W X R L where
  cover := (Set.union_comm _ _).trans s.cover
  apart := fun x hx y hy e => s.apart y hy x hx e.symm
  left := s.right
  right := s.left
  lhs := by rw [Set.inter_comm R L]; exact s.rhs
  rhs := by rw [Set.inter_comm R L]; exact s.lhs

variable (s : Split G W X L R)

include s in
lemma left_sub : L ⊆ W := fun _ h => s.cover ▸ (Or.inl h : _ ∈ L ∪ R)

include s in
lemma left_ssub : L ⊂ W := by
  obtain ⟨x,hx,m⟩ := s.right
  exact ⟨s.left_sub,fun h => m (h (s.flip.left_sub hx))⟩

include s in
/-- A flap touching the left open side cannot leave it, and all
its neighbors in the center lie in the closed left side. -/
lemma restrict (sub : X ⊆ W) (c : Flap G W (X ∪ (L ∩ R)) C)
    {x : V} (hx : x ∈ C) (m : x ∈ L) :
    (C ∪ rim G (X ∪ (L ∩ R)) C) ⊆ L := by
  have enter (v : V) (h : v ∈ C) (l : v ∈ L) : v ∈ L \ R :=
    ⟨l, fun r => (c.sub h).2 (Or.inr ⟨l,r⟩)⟩
  have step (u : V) (hu : u ∈ C) (l : u ∈ L) (v : V) (hv : v ∈ W) (e : G.Adj u v) :
      v ∈ L := by
    by_contra nv
    rw [← s.cover] at hv
    exact s.apart u (enter u hu l) v ⟨hv.resolve_left nv,nv⟩ e
  have all : C ⊆ L := fun _ hy => propagate c.conn (· ∈ L)
    (fun u hu l v hv => step u hu l v (c.sub hv).1) hx hy m
  rintro v (h | ⟨b,u,hu,e⟩)
  · exact all h
  exact step u hu (all hu) v (b.elim (fun j => sub j) (fun j => s.left_sub j.1)) e.symm

include s in
lemma side (sub : X ⊆ W) (c : Flap G W (X ∪ (L ∩ R)) C) :
    (C ∪ rim G (X ∪ (L ∩ R)) C) ⊆ L ∨
    (C ∪ rim G (X ∪ (L ∩ R)) C) ⊆ R := by
  obtain ⟨x,h⟩ := c.nonempty
  have hx := (c.sub h).1
  rw [← s.cover] at hx
  rcases hx with m | m
  · exact Or.inl (s.restrict sub c h m)
  right
  rw [Set.inter_comm L R] at c ⊢
  exact s.flip.restrict sub c h m

variable [Finite V]

include s in
/-- The left trace of the center has size at most the size of the
original request. The same overlap term occurs in both counts. -/
lemma bound (sub : X ⊆ W) :
    ((X ∩ L) ∪ (L ∩ R)).ncard ≤ X.ncard := by
  have eq : (X ∩ L) ∪ (X ∩ R) = X := by
    rw [← Set.inter_union_distrib_left, s.cover, Set.inter_eq_self_of_subset_left sub]
  have common : (X ∩ L) ∩ (L ∩ R) = (X ∩ L) ∩ (X ∩ R) := by
    ext x
    simp only [Set.mem_inter_iff]
    tauto
  have a := Set.ncard_union_add_ncard_inter (X ∩ L) (L ∩ R)
  have b := Set.ncard_union_add_ncard_inter (X ∩ L) (X ∩ R)
  rw [common] at a
  rw [eq] at b
  exact Nat.le_of_add_le_add_right ((a.le.trans (Nat.add_le_add_left s.rhs _)).trans b.ge)

include s in
/-- A closed side bounds the size of any rim it contains. -/
lemma rim_bound (sub : X ⊆ W) (h : (C ∪ rim G (X ∪ (L ∩ R)) C) ⊆ L) :
    (rim G (X ∪ (L ∩ R)) C).ncard ≤ X.ncard := by
  refine le_trans (Set.ncard_le_ncard ?_) (s.bound sub)
  intro x r
  exact r.1.elim (fun a => Or.inl ⟨a,h (Or.inr r)⟩) Or.inr

include s in
/-- A complete center of size at most twice the adhesion bound.
The same bound k still applies to all children. -/
theorem center (sub : X ⊆ W) (ne : X.Nonempty) (size : X.ncard ≤ k)
    (small : ∀ B : Set V, B.ncard ≤ 2*k → Good B ⊤) :
    Center G W X k Good (X ∪ (L ∩ R)) ⊤ := by
  have ss : (L ∩ R).ncard ≤ k :=
    (s.lhs.trans (Set.ncard_le_ncard Set.inter_subset_left)).trans size
  refine ⟨Set.union_subset sub (Set.inter_subset_left.trans s.left_sub),
    ne.mono Set.subset_union_left, Set.subset_union_left, IsClique.top _,
    fun _ _ _ _ e => e.ne, small _ ((Set.ncard_union_le _ _).trans (by omega)), ?_⟩
  intro C c
  refine ⟨IsClique.top _,?_⟩
  rcases s.side sub c with l | r
  · exact ⟨(s.rim_bound sub l).trans size,Set.ssubset_of_subset_of_ssubset l s.left_ssub⟩
  rw [Set.inter_comm L R] at r ⊢
  exact ⟨(s.flip.rim_bound sub r).trans size,
    Set.ssubset_of_subset_of_ssubset r s.flip.left_ssub⟩

end Split

#print axioms Split
#print axioms Split.flip
#print axioms Split.left_sub
#print axioms Split.left_ssub
#print axioms Split.restrict
#print axioms Split.side
#print axioms Split.bound
#print axioms Split.rim_bound
#print axioms Split.center

end GNRS.Structure
