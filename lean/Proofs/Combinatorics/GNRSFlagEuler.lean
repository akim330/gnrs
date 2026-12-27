import Proofs.Combinatorics.GNRSFlagGrowth

/-!
# Euler inequality with an arbitrary number of connected pieces

Color the flags constantly at a vertex and along every selected
edge. To reach the full graph, first attach edges joining distinct
colors until only one color remains. Each such step costs two units
relative to the maximum possible increase in boundary count.
This supplies the Euler bound also when the selected subgraph has
many isolated vertices.
-/

noncomputable section
open scoped Classical
namespace GNRS.Vortex.FlagMap
open SimpleGraph

variable {W I L : Type*} {G : SimpleGraph W} (D : FlagMap G I)
  {R : Set (Sym2 W)} {i j : I} {f : I → L}

/-- Labels of the components can be coarsened arbitrarily.
We only require the local invariance conditions. -/
structure Respects (R : Set (Sym2 W)) (f : I → L) : Prop where
  corner : ∀ i, f (D.c i) = f i
  vertex : ∀ i, f (D.b i) = f i
  side : ∀ i, D.edge i ∈ R → f (D.a i) = f i

namespace Respects
variable {D} (r : D.Respects R f)
include r

lemma stable (i) : f (D.mate R i) = f i := by
  by_cases h : D.edge i ∈ R
  · rw [D.mate_in h, r.side i h]
  · rw [D.mate_out h, r.vertex i]

lemma same (he : D.place R i = D.place R j) : f i = f j :=
  D.place_constant _ r.stable r.corner he

/-- If all edges join like colors then every flag has the same
color, by connectivity of the primal graph. -/
lemma all_same (gc : G.Connected) (same : ∀ i, f (D.a i) = f i) (i j : I) :
    f i = f j := by
  have h := D.all_faces (S := G.edgeSet) gc (fun _ => D.dual_b (D.edge_mem _)) i j
  induction h with
  | rel x y e =>
    rcases e with rfl | rfl | ⟨rfl,_⟩
    · exact (same x).symm
    · exact (r.corner x).symm
    · exact (r.vertex x).symm
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ hl hr => exact hl.trans hr

/-- Attaching one edge only requires agreement of labels on one
flag pair. The matching square supplies all the other pairs. -/
lemma attach (i : I) (h : f (D.a i) = f i) : D.Respects (insert (D.edge i) R) f := by
  refine ⟨r.corner,r.vertex,?_⟩
  intro x e
  rcases e with e | e
  · rcases D.same_edge e.symm with rfl | rfl | rfl | rfl
    · exact h
    · rw [D.ab, r.vertex, r.vertex,h]
    · rw [D.aa,h]
    · rw [D.ab,r.vertex,r.vertex,D.aa,h]
  · exact r.side x e

lemma map {M : Type*} (g : L → M) : D.Respects R (g ∘ f) :=
  ⟨fun x => congrArg g (r.corner x), fun x => congrArg g (r.vertex x),
    fun x e => congrArg g (r.side x e)⟩

end Respects

variable [Finite I] [Finite W]

/-- Changing one used color to another used color removes one
element from the range, independent of its multiplicity. -/
lemma recolor {f : I → L} {i j : I} (h : f i ≠ f j) :
    ∃ g : L → L, g (f i) = g (f j) ∧
      (Set.range (g ∘ f)).ncard + 1 = (Set.range f).ncard := by
  let g (x : L) := if x = f i then f j else x
  refine ⟨g,by simp [g],?_⟩
  have eq : Set.range (g ∘ f) = Set.range f \ {f i} := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      dsimp only [Function.comp_apply,g]
      split
      · exact ⟨⟨j,rfl⟩,Ne.symm h⟩
      · exact ⟨⟨y,rfl⟩,by assumption⟩
    · rintro ⟨⟨y,rfl⟩,ne⟩
      exact ⟨y,ite_eq_right ne⟩
  rw [eq]
  exact Set.ncard_sdiff_singleton_add_one ⟨i,rfl⟩

/-- Choosing one color per connected piece recovers the usual
Euler bound. Unused vertices can each have their own color. -/
theorem euler_bound (gc : G.Connected) (sub : R ⊆ G.edgeSet) (r : D.Respects R f) :
    Nat.card (D.faces ∅) + R.ncard + 2 * (Set.range f).ncard ≤
      Nat.card (D.boundary R) + G.edgeSet.ncard + 2 := by
  generalize eq : (Set.range f).ncard = n
  induction n using Nat.strong_induction_on generalizing R f with
  | ind n ih =>
    by_cases same : ∀ i, f (D.a i) = f i
    · have le : (Set.range f).ncard ≤ 1 := by
        apply (Set.ncard_le_one (Set.finite_range f)).mpr
        rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
        exact r.all_same gc same _ _
      have ub := D.complete_bound sub
      omega
    push Not at same
    obtain ⟨i,ne⟩ := same
    have out : D.edge i ∉ R := fun h => ne (r.side i h)
    have m : D.place R (D.mate (insert (D.edge i) R) i) ≠ D.place R i := by
      rw [D.mate_in (Set.mem_insert _ _)]
      exact fun h => ne (r.same h)
    obtain ⟨g,hg,size⟩ := recolor ne
    have sum := ih _ (show (Set.range (g ∘ f)).ncard < n by omega)
      (Set.insert_subset (D.edge_mem i) sub) ((r.map g).attach i hg) rfl
    have drop := (D.insert_switch out).merge m
    rw [Set.ncard_insert_of_notMem out] at sum
    omega

#print axioms Respects.stable
#print axioms Respects.same
#print axioms Respects.all_same
#print axioms Respects.attach
#print axioms Respects.map
#print axioms recolor
#print axioms euler_bound

end GNRS.Vortex.FlagMap
