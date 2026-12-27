import Proofs.Combinatorics.GNRSEarEnd
import Mathlib.Data.Fintype.Sum

/-!
# Combining disjoint parts of a crooked transaction

A panel contains some of the paths of a transaction. All its paths
use the same two cuts. Witnesses for the nonperipheral condition
may be taken from the total set of used vertices, so different
panels can witness one another.
-/

noncomputable section
namespace GNRS.Ear
open SimpleGraph Disc Set List

variable {V I J : Type*} {G : SimpleGraph V} {S X Y Z : Set V} {L : List V} {s t : V}

/-- Paths indexed by I cover X, while Z contains all proposed
witnesses, possibly including vertices of other panels. -/
structure Panel (G : SimpleGraph V) (S : Set V) (L : List V) (s t : V)
    (Z X : Set V) (I : Type*) where
  a : I → V
  b : I → V
  U : I → Set V
  cover : (⋃ i, U i) = X
  path : ∀ i, Thread G S (nodes L) (a i) (b i) (U i)
  apart : ∀ i j, i ≠ j → Disjoint (U i) (U j)
  left : ∀ i, Forward L s t (a i)
  right : ∀ i, Forward L t s (b i)
  inside : ∀ i, Visible L Z (a i) (b i)
  outside : ∀ i, Visible L Z (b i) (a i)

namespace Panel

variable (p : Panel G S L s t Z X I)

lemma sub (i) : p.U i ⊆ X := (Set.subset_iUnion p.U i).trans p.cover.subset

/-- Reverse both cuts and every path. -/
def flip : Panel G S L t s Z X I :=
  ⟨p.b,p.a,p.U,p.cover,fun i => (p.path i).symm,p.apart,p.right,p.left,p.outside,p.inside⟩

/-- Concatenate panels using a disjoint sum of index types. -/
def join (q : Panel G S L s t Z Y J) (sep : Disjoint X Y) :
    Panel G S L s t Z (X ∪ Y) (I ⊕ J) where
  a := Sum.elim p.a q.a
  b := Sum.elim p.b q.b
  U := Sum.elim p.U q.U
  cover := by
    conv => rhs; rw [← p.cover,← q.cover]
    ext v
    simp only [Set.mem_iUnion,Set.mem_union]
    constructor
    · rintro ⟨i|j,m⟩
      · exact .inl ⟨i,m⟩
      exact .inr ⟨j,m⟩
    rintro (⟨i,m⟩|⟨j,m⟩)
    · exact ⟨.inl i,m⟩
    exact ⟨.inr j,m⟩
  path := by rintro (i|j); exact p.path i; exact q.path j
  apart := by
    rintro (i|j) (k|l) ne
    · exact p.apart i k (fun e => ne (congrArg _ e))
    · exact sep.mono (p.sub i) (q.sub l)
    · exact sep.symm.mono (q.sub j) (p.sub k)
    exact q.apart j l (fun e => ne (congrArg _ e))
  left := by rintro (i|j); exact p.left i; exact q.left j
  right := by rintro (i|j); exact p.right i; exact q.right j
  inside := by rintro (i|j); exact p.inside i; exact q.inside j
  outside := by rintro (i|j); exact p.outside i; exact q.outside j

include p in
theorem complete [Fintype I] (nd : L.Nodup) (hs : s ∈ L) (ht : t ∈ L) (st : s ≠ t)
    (done : Z ⊆ X) : Crooked G S L.get (Fintype.card I) := by
  have sub : Z ⊆ ⋃ i, p.U i := p.cover.symm ▸ done
  exact pattern nd hs ht st p.a p.b p.U p.path p.apart p.left p.right
    (fun i => (p.inside i).mono sub) (fun i => (p.outside i).mono sub)

end Panel

/-- The middle panel, with a cut between the endpoints of each
of its paths in each direction. -/
def Ladder.panel {A B : List V} {n : ℕ} (m : Ladder G S (nodes L) A B n)
    (hs : s ∈ Z) (ht : t ∈ Z) (cross : ∀ i, Subcycle [s,m.x i,t,m.y i] L) :
    Panel G S L s t Z m.tracks (Fin n) :=
  ⟨m.x,m.y,m.bar,rfl,m.path,m.apart,
    fun i => .inr (cross i).front,fun i => .inr (cross i).turn.turn.front,
    fun i => ⟨t,ht,(cross i).turn.front⟩,fun i => ⟨s,hs,(cross i).turn.turn.turn.front⟩⟩

#print axioms Panel
#print axioms Panel.sub
#print axioms Panel.flip
#print axioms Panel.join
#print axioms Panel.complete
#print axioms Ladder.panel
end GNRS.Ear
