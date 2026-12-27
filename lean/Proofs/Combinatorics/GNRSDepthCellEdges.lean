import Proofs.Combinatorics.GNRSDepthSystem
import Proofs.Combinatorics.GNRSDepthRestore
import Proofs.Combinatorics.GNRSEarComplete

/-!
# Compressing each cell before assembling its rendition

Keep the surface and all ordered ports. A nonapex vertex in the
interior of one cell has no nonapex neighbor outside it. Indeed
an old residual component only sees the surface, and the other
cells are disjoint. Thus its deleted part has the same attachment
bound in the full graph as in the cell, apart from the apices.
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

/-- Edges of the surface and of the cell graphs, without extra labels. -/
def combined (A : Surface S (Set.range L) d) (cell : Fin q → Set V)
    (E : Fin q → SimpleGraph V) : SimpleGraph V where
  Adj x y := A.original.Adj x y ∨ ∃ i, x ∈ cell i ∧ y ∈ cell i ∧ (E i).Adj x y
  symm := by
    constructor
    rintro x y (e|⟨i,u,v,e⟩)
    · exact .inl e.symm
    exact .inr ⟨i,v,u,e.symm⟩
  loopless := by
    constructor
    rintro x (e|⟨_,_,_,e⟩) <;> exact e.ne rfl

/-- Keep the necessary set of vertices separately in each cell. -/
structure Trimming (L : Fin q → List V) (cell : Fin q → Set V)
    (E : Fin q → SimpleGraph V) (K : Fin q → Set V) : Prop where
  keep : ∀ i, Disc.nodes (L i) ⊆ K i
  sub : ∀ i, K i ⊆ cell i
  small : ∀ i, Disc.Small (E i) (cell i) (K i)

def reduced (cell K : Fin q → Set V) (E : Fin q → SimpleGraph V) (i : Fin q) :=
  Disc.torso (E i) (cell i \ K i)

namespace System

variable (h : System G Z A cell E) (t : Trimming L cell E K)

include h in
lemma unique (m : x ∈ cell i) (u : x ∈ cell j) : i = j :=
  by_contra fun ne => Set.disjoint_left.mp (h.apart i j ne) m u

include h in
lemma internal (hx : x ∈ cell i) (off : x ∉ S) (nz : x ∉ Z) (clear : y ∉ Z)
    (e : G.Adj x y) : y ∈ cell i ∧ (E i).Adj x y := by
  have m : x ∈ unionCells S cell \ Z := ⟨.inr ⟨i,hx⟩,nz⟩
  have u : y ∈ unionCells S cell := by
    by_contra out
    obtain ⟨C,c,r⟩ := Flap.exists_mem G
      (show y ∈ Set.univ \ (unionCells S cell ∪ Z) from ⟨trivial,not_or.mpr ⟨out,clear⟩⟩)
    exact off ((h.holes C c).1 ⟨⟨m.1,y,r,e⟩,nz⟩)
  rcases h.edges _ m _ ⟨u,clear⟩ e with a | ⟨j,r,s,b⟩
  · exact (off (A.first a)).elim
  obtain rfl := h.unique hx r
  exact ⟨s,b⟩

include h t

lemma overlap (i) : S ∩ K i = Disc.nodes (L i) := by
  exact Set.Subset.antisymm ((inter_subset_inter_right S (t.sub i)).trans
    (h.meet i).subset) (subset_inter (h.base i) (t.keep i))

lemma retained (m : x ∈ unionCells S K) (u : x ∈ cell i) : x ∈ K i := by
  rcases m with r|⟨j,r⟩
  · exact t.keep i ((h.meet i).subset ⟨r,u⟩)
  obtain rfl := h.unique u (t.sub j r)
  exact r

lemma live_edges (hx : x ∈ unionCells S K \ Z) (hy : y ∈ unionCells S K \ Z)
    (e : G.Adj x y) : (combined A K (reduced cell K E)).Adj x y := by
  have sub : unionCells S K ⊆ unionCells S cell :=
    union_subset_union Subset.rfl (fun _ ⟨i,u⟩ => ⟨i,t.sub i u⟩)
  rcases h.edges x ⟨sub hx.1,hx.2⟩ y ⟨sub hy.1,hy.2⟩ e with a|⟨i,u,v,b⟩
  · exact .inl a
  exact .inr ⟨i,h.retained t hx.1 u,h.retained t hy.1 v,Disc.torso_edge _ b⟩


#print axioms unique
#print axioms internal
#print axioms overlap
#print axioms retained
#print axioms live_edges

end System
#print axioms combined
#print axioms Trimming
#print axioms reduced
end Surface
end GNRS.Depth
