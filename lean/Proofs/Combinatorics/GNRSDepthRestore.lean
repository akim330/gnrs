import Proofs.Combinatorics.GNRSDepthDisk
import Proofs.Combinatorics.GNRSDiscLinks

/-!
# Restoring components after compression inside a cell

Allow the intermediate center to contain isolated vertices introduced
by working on a fixed ambient type. Intersect the answer with the
retained set. Given an old flap containing a retained vertex, use
the last transition into its new flap to account for every old
attachment. A flap wholly inside the deleted set instead uses the
clique created by compression. The bound does not accumulate.
-/

noncomputable section
open scoped Classical
namespace GNRS.Depth
open SimpleGraph Structure Set

variable {V : Type*} {G H F : SimpleGraph V} {U S Z B C D T : Set V}
  {a g p k q n : ℕ} {x y : V}

/-- A central piece retaining S, before testing against a grid.
Here k controls the transaction depth. -/
def Central (G : SimpleGraph V) (S : Set V) (a g p k : ℕ) : Prop :=
  ∃ (B : Set V) (F : SimpleGraph V), S ⊆ B ∧
    Admissible a g p (2*(k-1)+2) B F ∧
    (∀ x ∈ B, ∀ y ∈ B, G.Adj x y → F.Adj x y) ∧
    ∀ C, Flap G Set.univ B C → F.IsClique (rim G B C) ∧
      (rim G B C).ncard ≤ a + max 3 (2*(k-1)+1)

/-- A supergraph of the torso on U. Outside U the intermediate
graph can be arbitrary. Only the original attachments are counted. -/
structure Compression (G H : SimpleGraph V) (U : Set V) (q : ℕ) : Prop where
  edges : ∀ ⦃x y⦄, x ∈ U → y ∈ U → G.Adj x y → H.Adj x y
  holes : ∀ C, Disjoint C U → (G.induce C).Connected →
    H.IsClique (rim G U C) ∧ (rim G U C).ncard ≤ q

namespace Compression

variable (h : Compression G H U q)
include h

lemma edge (hx : x ∈ U) (hy : y ∈ U) (ne : x ≠ y) (link : Disc.Link G (T \ U) x y) :
    H.Adj x y := by
  rcases link with e|⟨A,s,b⟩
  · exact h.edges hx hy e
  have dis : Disjoint A U := Set.disjoint_left.mpr fun _ m => (s m).2
  exact (h.holes _ dis b.conn).1 ⟨hx,b.left⟩ ⟨hy,b.right⟩ ne

/-- Only a nonretained path can intervene between an attachment
and the new flap. Such a path has already become a torso edge. -/
lemma contacts (f : Flap G Set.univ (B ∩ U) C)
    (d : Flap H Set.univ B D) (meet : (C ∩ (D ∩ U)).Nonempty) :
    rim G (B ∩ U) C ⊆ rim H B D := by
  obtain ⟨z,hz⟩ := meet
  rintro x ⟨⟨xb,xu⟩,y,yc,e⟩
  have off : x ∉ D := fun m => (d.sub m).2 xb
  have cov : insert x C ∩ U ⊆ U \ D ∪ D ∩ U :=
    fun u m => if h : u ∈ D then .inr ⟨h,m.2⟩ else .inl ⟨m.2,h⟩
  have dis : Disjoint (U \ D) (D ∩ U) := Set.disjoint_left.mpr fun _ m k => m.2 k.1
  obtain ⟨u,⟨hu,uu,no⟩,v,⟨_,vd,vu⟩,link⟩ :=
    Disc.transition (x := x) (y := z) (X := U \ D) (Y := D ∩ U) (Disc.insert_connected f.conn yc e) ⟨.inl rfl,xu,off⟩
      ⟨.inr hz.1,hz.2⟩ dis cov
  have a := h.edge uu vu (fun eq => no (eq.symm ▸ vd)) link
  rcases hu with eq | uc
  · exact ⟨xb,v,vd,(show u = x from eq) ▸ a⟩
  exact (no (d.closed v vd u ⟨trivial,fun b => (f.sub uc).2 ⟨b,uu⟩⟩ a.symm)).elim

/-- Pull an admissible bag through the compression. A small
component may be attached anywhere, including inside a vortex. -/
theorem restore [Finite V] (sub : S ⊆ U) (le : q ≤ a + max 3 (2*(k-1)+1))
    (good : Central H S a g p k) : Central G S a g p k := by
  obtain ⟨B,F,b,⟨Z,hz,ok⟩,edges,joins⟩ := good
  refine ⟨B ∩ U,F,subset_inter b sub,⟨Z,hz,?_⟩,
    fun x hx y hy e => edges x hx.1 y hy.1 (h.edges hx.2 hy.2 e),?_⟩
  · let i : ↥((B ∩ U) \ Z) → ↥(B \ Z) := fun x => ⟨x,x.property.1.1,x.property.2⟩
    exact ok.subgraph i (fun _ _ e => Subtype.ext (congrArg (fun t : ↥(B \ Z) => t.val) e)) (fun _ _ e => e)
  intro C f
  by_cases dis : Disjoint C U
  · obtain ⟨cl,size⟩ := h.holes C dis f.conn
    have s : rim G (B ∩ U) C ⊆ rim G U C := fun _ hx => ⟨hx.1.2,hx.2⟩
    exact ⟨fun x hx y hy ne => edges x hx.1.1 y hy.1.1 (cl (s hx) (s hy) ne),
      (ncard_le_ncard s).trans (size.trans le)⟩
  obtain ⟨z,zc,zu⟩ := Set.not_disjoint_iff.mp dis
  obtain ⟨D,d,zd⟩ := Flap.exists_mem H
    (show z ∈ Set.univ \ B from ⟨trivial,fun zb => (f.sub zc).2 ⟨zb,zu⟩⟩)
  have s := h.contacts f d ⟨z,zc,zd,zu⟩
  obtain ⟨cl,size⟩ := joins _ d
  exact ⟨fun _ hx _ hy => cl (s hx) (s hy),(ncard_le_ncard s).trans size⟩


#print axioms edge
#print axioms contacts
#print axioms restore

end Compression
#print axioms Central
#print axioms Compression
end GNRS.Depth
