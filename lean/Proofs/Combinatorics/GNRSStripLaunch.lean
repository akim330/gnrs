import Proofs.Combinatorics.GNRSChannelAnnulusExtend
import Proofs.Combinatorics.GNRSGridInterfaces

/-!
# Adding the first radial step to an unrestricted linkage

A path selected by Menger may touch additional vertices of its
terminal wheel. Start the two new protected bands one row later.
A separate extension in each selected column reaches the new
root and meets the linkage only at its own original gate.
-/

noncomputable section
namespace GNRS.Flat.Channel
open SimpleGraph Disc Set

variable {V : Type*} {G H : SimpleGraph V} {A B S T X Y D E K J : Set V}
    {k w : ℕ} {F W R : Fin k → Set V} {u v x y : Fin k → V}


/-- Disjoint extensions between a set D holding the old paths
and a protected band E. Each extension meets D and E only at
its own prescribed ends. -/
structure Launch (G : SimpleGraph V) (S D E : Set V)
    (u x : Fin k → V) (F : Fin k → Set V) : Prop where
  inside : ∀ i, F i ⊆ S
  conn : ∀ i, (G.induce (F i)).Connected
  first : ∀ i, u i ∈ F i
  last : ∀ i, x i ∈ F i
  before : ∀ i, ∀ z ∈ F i, z ∈ D → z = u i
  after : ∀ i, ∀ z ∈ F i, z ∈ E → z = x i
  apart : ∀ i j, i ≠ j → Disjoint (F i) (F j)

namespace Launch

lemma isolated (a : Launch G S D E u x F) (old : Across G D ∅ u v W)
    {i j : Fin k} (ne : i ≠ j) : Disjoint (F i) (W j) := by
  apply Set.disjoint_left.mpr
  intro z m n
  have eq := a.before i z m (old.sub j n)
  exact Set.disjoint_left.mp (old.apart i j ne) (old.first i) (eq ▸ n)

lemma flip (h : Across G D ∅ u v W) : Across G D ∅ v u W :=
  ⟨h.sub,h.conn,h.last,h.first,fun _ _ _ e => e.elim,h.apart⟩

/-- The two rows of extensions are in disjoint sectors. Their
intersections with the old paths are prescribed, so the unions
remain pairwise disjoint. -/
theorem add (a : Launch G S D E u x F) (b : Launch G S D E v y R)
    (old : Across G D ∅ u v W) (sub : D ⊆ S) (free : Disjoint D E)
    (apart : ∀ i j, Disjoint (F i) (R j)) :
    Across G S E x y (fun i => (F i ∪ W i) ∪ R i) := by
  refine ⟨fun i => union_subset (union_subset (a.inside i) ((old.sub i).trans sub))
    (b.inside i),?_,fun i => .inl (.inl (a.last i)),fun i => .inr (b.last i),?_,?_⟩
  · intro i
    have c := induce_union_connected (a.conn i).preconnected (old.conn i).preconnected
      ⟨_,a.first i,old.first i⟩
    exact induce_union_connected c.preconnected (b.conn i).preconnected
      ⟨_,.inr (old.last i),b.first i⟩
  · rintro i z ((m|m)|m) e
    · exact .inl (a.after i z m e)
    · exact (Set.disjoint_left.mp free (old.sub i m) e).elim
    exact .inr (b.after i z m e)
  intro i j ne
  simp only [Set.disjoint_union_left,Set.disjoint_union_right]
  exact ⟨⟨⟨⟨a.apart i j ne,(a.isolated old ne.symm).symm⟩,(apart j i).symm⟩,
    ⟨⟨a.isolated old ne,old.apart i j ne⟩,b.isolated (flip old) ne⟩⟩,
    ⟨⟨apart i j,(b.isolated (flip old) ne.symm).symm⟩,b.apart i j ne⟩⟩

end Launch

#print axioms Launch
#print axioms Launch.isolated
#print axioms Launch.flip
#print axioms Launch.add
end GNRS.Flat.Channel
