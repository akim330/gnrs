import Proofs.Combinatorics.GNRSDepthCellEdges

/-!
# The attachment of each deleted component in all cells at once

After reducing every cell there are two possibilities. A component
outside the new retained set is either in the deleted part of one
cell or in an old flap of the surface system. In both cases all
nonapex neighbors form a clique of size at most three.
-/

noncomputable section
open scoped Classical
namespace GNRS.Depth
open SimpleGraph Structure Set

variable {V : Type*} {G H F : SimpleGraph V} {U S Z B C D T : Set V}
  {a g p k q n : ℕ} {x y : V}

namespace Surface

variable {d m : ℕ} {L : Fin q → List V} {A : Surface S (Set.range L) d}
  {cell K : Fin q → Set V} {E : Fin q → SimpleGraph V} {i j : Fin q}

namespace System
variable (h : System G Z A cell E) (t : Trimming L cell E K)

local notation "R" => unionCells S K
local notation "H₀" => combined A K (reduced cell K E)

include h t

lemma cell_deleted (dis : Disjoint C (R ∪ Z)) (conn : (G.induce C).Connected)
    (m : x ∈ C) (u : x ∈ cell i) :
    C ⊆ cell i \ K i ∧ ((E i).induce C).Connected ∧
      Structure.rim G R C \ Z ⊆ Disc.ports (E i) (K i) C := by
  have off {z} (v : z ∈ C) : z ∉ S ∧ z ∉ Z :=
    ⟨fun b => Set.disjoint_left.mp dis v (.inl (.inl b)),
      fun b => Set.disjoint_left.mp dis v (.inr b)⟩
  have inCell : C ⊆ cell i :=
    fun _ b => Disc.propagate conn m u
      (fun _ p _ q e l => (h.internal l (off p).1 (off p).2 (off q).2 e).1) b
  refine ⟨fun z b => ⟨inCell b,fun l => Set.disjoint_left.mp dis b (.inl (.inr ⟨i,l⟩))⟩,
    conn.mono ?_,?_⟩
  · intro z w e
    exact (h.internal (inCell z.property) (off z.property).1 (off z.property).2
      (off w.property).2 e).2
  rintro y ⟨⟨b,z,c,e⟩,w⟩
  obtain ⟨inside,f⟩ := h.internal (inCell c) (off c).1 (off c).2 w e.symm
  exact ⟨h.retained t b inside,z,c,f.symm⟩

lemma old_deleted [Finite V] (dis : Disjoint C (R ∪ Z)) (conn : (G.induce C).Connected)
    (out : ¬ ∃ x ∈ C, ∃ i, x ∈ cell i) :
    (H₀).IsClique (Structure.rim G R C \ Z) ∧ (Structure.rim G R C \ Z).ncard ≤ 3 := by
  obtain ⟨x,m⟩ := Disc.inhabited conn
  have sub : C ⊆ Set.univ \ (unionCells S cell ∪ Z) := by
    intro y b
    refine ⟨trivial,?_⟩
    rintro ((s|⟨i,c⟩)|z)
    · exact Set.disjoint_left.mp dis b (.inl (.inl s))
    · exact out ⟨y,b,i,c⟩
    exact Set.disjoint_left.mp dis b (.inr z)
  obtain ⟨D,f,d⟩ := Flap.exists_mem G (sub m)
  have cd : C ⊆ D :=
    fun _ b => Disc.propagate conn m d (fun u _ v c e l => f.closed u l v (sub c) e) b
  have sub' : R ⊆ unionCells S cell :=
    union_subset_union Subset.rfl (fun _ ⟨i,u⟩ => ⟨i,t.sub i u⟩)
  have inc : Structure.rim G R C \ Z ⊆ Structure.rim G (unionCells S cell) D \ Z := by
    rintro z ⟨⟨s,y,c,e⟩,u⟩
    exact ⟨⟨sub' s,y,cd c,e⟩,u⟩
  obtain ⟨_,size,cl⟩ := h.holes D f
  exact ⟨fun _ a _ b ne => .inl (cl (inc a) (inc b) ne),
    (ncard_le_ncard inc).trans size⟩

lemma deleted [Finite V] (dis : Disjoint C (R ∪ Z)) (conn : (G.induce C).Connected) :
    (H₀).IsClique (Structure.rim G R C \ Z) ∧ (Structure.rim G R C \ Z).ncard ≤ 3 := by
  by_cases hit : ∃ x ∈ C, ∃ i, x ∈ cell i
  · obtain ⟨x,m,i,u⟩ := hit
    obtain ⟨s,c,b⟩ := h.cell_deleted t dis conn m u
    refine ⟨?_,(ncard_le_ncard b).trans (t.small i C s c)⟩
    intro y l z r ne
    exact .inr ⟨i,(b l).1,(b r).1,ne,.inr ⟨C,s,c,(b l).2,(b r).2⟩⟩
  exact h.old_deleted t dis conn hit


#print axioms cell_deleted
#print axioms old_deleted
#print axioms deleted

end System
end Surface
end GNRS.Depth
