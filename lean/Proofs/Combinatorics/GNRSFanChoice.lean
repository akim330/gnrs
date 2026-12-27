import Proofs.Combinatorics.GNRSFanBasic
import Proofs.Combinatorics.GNRSGridMenger

/-!
# Choosing the near side of a separation

For KTW's Lemma `sep1-2`, maximize the size of the first side A
subject to the order bound and to every vertex in A reaching X
within A. Among ties minimize the order. When comparing with an
arbitrary larger first side, first discard its components missing X.
This keeps all of A and can only decrease the proposed order.
-/

namespace GNRS.Fan
open Set SimpleGraph Disc
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {X Y A B C D : Set V} {k : ℕ}

/-- An admissible separation of order at most k. The root condition
on the whole near side will make it connected when the apex is
restored. The terminal sets can overlap and can be empty. -/
structure Candidate (G : SimpleGraph V) (X Y : Set V) (k : ℕ) (A B : Set V) : Prop where
  sep : Grid.Separation G A B
  left : X ⊆ A
  right : Y ⊆ B
  size : (A ∩ B).ncard ≤ k
  root : ∀ v ∈ A, ∃ x ∈ X, Via G A x v

/-- Every admissible extension has the same first side and cannot
have smaller order. -/
structure Optimal (G : SimpleGraph V) (X Y : Set V) (k : ℕ) (A B : Set V) : Prop
    extends Candidate G X Y k A B where
  best : ∀ C D, Candidate G X Y k C D → A ⊆ C →
    A = C ∧ (A ∩ B).ncard ≤ (C ∩ D).ncard

variable [Fintype V]

/-- Keep the union of components meeting X. A neighbor in A of a
kept vertex is kept too, so moving the other components to the far
side creates no crossing edge. -/
lemma reduce (sep : Grid.Separation G A B) (left : X ⊆ A) (right : Y ⊆ B)
    (size : (A ∩ B).ncard ≤ k) :
    ∃ C D, Candidate G X Y k C D ∧ (C ∩ D).ncard ≤ (A ∩ B).ncard ∧
      ∀ v, (∃ x ∈ X, Via G A x v) → v ∈ C := by
  let C := {v | ∃ x ∈ X, Via G A x v}
  let D := B ∪ Cᶜ
  have sub : C ⊆ A := by
    rintro v ⟨x,_,h⟩
    exact h.finish
  have bound : (C ∩ D).ncard ≤ (A ∩ B).ncard := by
    refine ncard_le_ncard ?_
    exact fun _ h => ⟨sub h.1,h.2.resolve_right (fun bad => bad h.1)⟩
  refine ⟨C,D,⟨⟨?_,?_⟩,?_,right.trans subset_union_left,bound.trans size,?_⟩,
    bound,fun _ h => h⟩
  · exact eq_univ_of_forall fun v => or_iff_not_imp_left.mpr fun hv => .inr hv
  · intro u hu v hv e
    have uB : u ∉ B := fun h => hu.2 (.inl h)
    by_cases va : v ∈ A
    · obtain ⟨x,hx,p⟩ := hu.1
      exact hv.2 ⟨x,hx,p.step va e⟩
    have cov : v ∈ A ∪ B := sep.cover.symm ▸ mem_univ v
    exact sep.apart u ⟨sub hu.1,uB⟩ v ⟨cov.resolve_left va,va⟩ e
  · exact fun x hx => ⟨x,hx,Via.refl G (left hx)⟩
  · rintro v ⟨x,hx,R,rs,rc,xr,vr⟩
    -- The same connected witness works. All of R is reachable.
    exact ⟨x,hx,R,fun _ hr => ⟨x,hx,Via.along rc rs xr hr⟩,rc,xr,vr⟩

/-- Menger supplies a first feasible cut. The two finite optimizations
use Mathlib's extrema of an image, also when both terminal sets are
empty. -/
theorem choose_cut (no : ¬ Grid.Linkage G X Y (k+1)) :
    ∃ A B, Optimal G X Y k A B := by
  have start : ∃ A B, Grid.Separation G A B ∧ X ⊆ A ∧ Y ⊆ B ∧ (A ∩ B).ncard ≤ k := by
    by_contra none
    apply no
    apply Grid.menger
    intro A B s x y
    exact Nat.lt_of_not_ge fun le => none ⟨A,B,s,x,y,le⟩
  obtain ⟨P,Q,sep,x,y,small⟩ := start
  obtain ⟨P',Q',h,_,_⟩ := reduce sep x y small
  let first := {A | ∃ B, Candidate G X Y k A B}
  obtain ⟨A,⟨D,hD⟩,maximal⟩ :=
    Set.exists_max_image first Set.ncard (toFinite _) ⟨P',Q',h⟩
  let second := {B | Candidate G X Y k A B}
  obtain ⟨B,hB,least⟩ := Set.exists_min_image second (fun B => (A ∩ B).ncard)
    (toFinite _) ⟨D,hD⟩
  refine ⟨A,B,⟨hB,?_⟩⟩
  intro C E c sub
  have eq := eq_of_subset_of_ncard_le sub (maximal C ⟨E,c⟩)
  subst C
  exact ⟨rfl,least E c⟩

/-- Compare even with a separation that has irrelevant components
on its near side. Every vertex in the old A survives the reduction. -/
lemma Optimal.compare (h : Optimal G X Y k A B) (sep : Grid.Separation G C D)
    (sub : A ⊆ C) (far : Y ⊆ D) (small : (C ∩ D).ncard ≤ k) :
    (A ∩ B).ncard ≤ (C ∩ D).ncard := by
  obtain ⟨C',D',c,le,keep⟩ := reduce sep (h.left.trans sub) far small
  have inc : A ⊆ C' := by
    intro v hv
    obtain ⟨x,hx,p⟩ := h.root v hv
    exact keep v ⟨x,hx,p.mono sub⟩
  exact (h.best C' D' c inc).2.trans le

#print axioms reduce
#print axioms choose_cut
#print axioms Optimal.compare
end GNRS.Fan
