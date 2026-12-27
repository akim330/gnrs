import Proofs.Combinatorics.GNRSEarPeel

/-!
# A safe step of the cylindrical rendition

An ear selected behind the protecting set has both required properties.
Its disk can be fitted along the ambient rim, and no crooked transaction
of the specified order can appear on the remaining rim unless one
already existed. The recursion uses only the strict loss of vertices.
-/

noncomputable section
namespace GNRS.Ear
open SimpleGraph Disc Set List

variable {V I : Type*} {G H : SimpleGraph V} {S Z F K X : Set V}
  {w : Arcs V} {L : List V} {T : I → Set V} {k d : ℕ}

/-- Data consumed by one application of the inductive step. -/
def Step (G : SimpleGraph V) (S : Set V) (L : List V) (k : ℕ) : Prop :=
  ∃ a c W O P D E J, Peel G S L a c W O P D E ∧
    Patch G (nodes P ∪ D) (P.reverse ++ W) J ∧
    (Crooked G (nodes P ∪ E) (P ++ O).get k → Crooked G S L.get k)

theorem Gate.step [Finite V] [Fintype I] (g : Gate G S L w Z H K F)
    (seed : Seed G w Z X T) (hk : 4 ≤ k) (size : 2 * k + 2 ≤ Fintype.card I) :
    Step G S L k := by
  have : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨P,split,path,_,off⟩ := g.choose seed
  have sel : Selected G S L w Z H K F P := ⟨g,split,path⟩
  have out := outer seed w.O
  have cut := sel.peel out
  obtain ⟨J,disk⟩ := sel.patch out
  refine ⟨_,_,_,_,_,_,_,J,cut,disk,?_⟩
  have protect := sel.shelter out
  have outside (i) := (sel.marker seed i (off i)).trans sel.right
  have nd := (w.rotated P w.O).nodup_iff.mp cut.next_nd
  exact cut.lift hk (w.rotated P w.O).symm protect.quiet size seed.buffers seed.apart
    (fun i => (outside i).trans subset_union_right)
    (fun i => Set.subset_inter (seed.near i) ((outside i).trans subset_union_right))
    (w.span seed.spans nd)

/-- Local-to-global induction, uniform in the size of the original
rim. The only hypothesis still required is the existence of an ear
when the bounded-depth alternative fails. -/
theorem by_steps [Finite V] {S : Set V} {L : List V}
    (step : ∀ D ⊆ S, ∀ R : List V, R.Nodup → 3 ≤ R.length → nodes R ⊆ D →
      Robust G D (nodes R) → ¬ Crooked G D R.get k →
      ¬ Depth.Bounded (Steiner.internal G D) R.get d → Step G D R k)
    (nd : L.Nodup) (long : 3 ≤ L.length) (inside : nodes L ⊆ S)
    (robust : Robust G S (nodes L)) (absent : ¬ Crooked G S L.get k) :
    Rendition G d S L := by
  by_cases b : Depth.Bounded (Steiner.internal G S) L.get d
  · exact .vortex nd long inside b
  obtain ⟨a,c,W,O,P,D,E,J,cut,disk,lift⟩ :=
    step S Subset.rfl L nd long inside robust absent b
  refine .peel cut disk (by_steps (S := nodes P ∪ E) (L := P ++ O) (fun _ h => step _ (h.trans cut.smaller.1))
    cut.next_nd cut.next_long cut.next_inside (cut.next_robust robust) (fun p => absent (lift p)))
termination_by S.ncard
decreasing_by exact Set.ncard_lt_ncard cut.smaller

#print axioms Step
#print axioms Gate.step
#print axioms by_steps
end GNRS.Ear
