import Proofs.Combinatorics.GNRSFlagSupport

/-!
# Sides of a face of a simple test graph

Each new side has a flag at each end. The exits of any one old
vertex on a new boundary come in even numbers. If all exits there
had the same neighbor, simplicity would force both flags of the
unique edge at that end to occur on the boundary. Then the entire
old vertex would lie on the boundary, contrary to the existence of
a different neighbor. This handles possible repetitions on the
boundary without a simple-cycle assumption.
-/

noncomputable section
open scoped Classical
namespace GNRS.Vortex.FlagMap

variable {W I : Type*} {G : SimpleGraph W} (D : FlagMap G I)
  {R S : Set (Sym2 W)} {K : Set (D.boundary R)} {i j : I}

/-- The added edges form a simple graph on K with at least two
different neighbors at each vertex. -/
structure Web (R S : Set (Sym2 W)) (K : Set (D.boundary R))
    extends D.Test R S K where
  loopless : ∀ i, D.edge i ∈ S \ R → D.place R (D.a i) ≠ D.place R i
  simple : ∀ i j, D.edge i ∈ S \ R → D.edge j ∈ S \ R →
    D.place R i = D.place R j → D.place R (D.a i) = D.place R (D.a j) →
    D.edge i = D.edge j
  another : ∀ u ∈ K, ∀ v, ∃ i, D.edge i ∈ S \ R ∧ D.place R i = u ∧ D.place R (D.a i) ≠ v

/-- On a new boundary, a flag of an added edge is an exit. -/
lemma exit_new {u : D.boundary R}
    (e : D.place R i = u) (out : D.place R (D.mate S i) ≠ u)
    (sub : R ⊆ S) : D.edge i ∈ S \ R := by
  by_contra h
  have iff : D.edge i ∈ S ↔ D.edge i ∈ R := ⟨fun k => by_contra fun n => h ⟨k,n⟩,fun x => sub x⟩
  have m : D.mate S i = D.mate R i := by simp only [mate,iff]
  exact out (by rw [m,D.place_mate,e])

namespace Web
variable {D} (w : D.Web R S K)
include w

/-- A component meeting a used vertex has to visit some added edge
at that vertex. Otherwise it contains the entire old component. -/
lemma appears {z : D.boundary S} (hz : z ∈ D.touched S K) :
    ∃ i, D.edge i ∈ S \ R ∧ D.place S i = z := by
  obtain ⟨x,rfl,mem⟩ := hz
  by_contra none
  let f (i) := D.place S i = D.place S x
  have hm (i) : f (D.mate R i) = f i := by
    by_cases he : D.edge i ∈ S \ R
    · have hi : ¬ f i := fun h => none ⟨i,he,h⟩
      have hj : ¬ f (D.mate R i) := fun h =>
        none ⟨_,by rwa [D.edge_mate],h⟩
      exact propext (iff_of_false hj hi)
    have iff : D.edge i ∈ S ↔ D.edge i ∈ R :=
      ⟨fun k => by_contra fun n => he ⟨k,n⟩,fun x => w.sub x⟩
    have m : D.mate S i = D.mate R i := by simp only [mate,iff]
    simp only [f,← m,D.place_mate]
  obtain ⟨i,he,atx,_⟩ := w.another _ mem (D.place R x)
  have e := D.place_constant f hm (fun _ => by simp [f]) atx
  exact none ⟨i,he,Eq.mpr e rfl⟩

variable [Finite I]

/-- An exit at i forces another at the same old vertex and in the
same new face. -/
lemma twice (e : D.edge i ∈ S \ R) :
    ∃ j, j ≠ i ∧ D.place S j = D.place S i ∧ D.place R j = D.place R i ∧
      D.edge j ∈ S \ R := by
  have h : D.place R (D.mate S i) ≠ D.place R i := by
    rw [D.mate_in e.1]
    exact w.loopless _ e
  obtain ⟨j,ne,hs,hr,leave⟩ := D.second_exit (D.place_c R) i h
  exact ⟨j,ne,hs,hr,D.exit_new hr leave w.sub⟩

omit [Finite I] in
/-- A second exit on an edge with the same two labels must use
the other flag at this end of that edge. -/
lemma opposite (e : D.edge i ∈ S \ R) (g : D.edge j ∈ S \ R)
    (ne : j ≠ i) (same : D.place R j = D.place R i)
    (other : D.place R (D.a j) = D.place R (D.a i)) : j = D.b i := by
  have h := w.simple _ _ e g same.symm other.symm
  rcases D.same_edge h with h | h | h | h
  · exact (ne h).elim
  · exact h
  · rw [h] at same
    exact (w.loopless _ e same).elim
  · rw [h,w.start.vertex] at same
    exact (w.loopless _ e same).elim

/-- Looking from the initial vertex of this side, one can find
another side on this face to a different vertex. -/
lemma next (e : D.edge i ∈ S \ R) :
    ∃ j, D.edge j ∈ S \ R ∧ D.place S j = D.place S i ∧
      D.place R j = D.place R i ∧ D.place R (D.a j) ≠ D.place R (D.a i) := by
  by_contra! none
  let f (x) := D.place R x = D.place R i ∧ D.place S x = D.place S i
  have stay (x) (hx : f x) : f (D.mate R x) := by
    refine ⟨(D.place_mate _ x).trans hx.1,?_⟩
    by_cases g : D.edge x ∈ S \ R
    · obtain ⟨j,ne,same,atx,gj⟩ := w.twice g
      have a := none _ g hx.2 hx.1
      have b := none _ gj (same.trans hx.2) (atx.trans hx.1)
      rw [D.mate_out g.2,← w.opposite g gj ne atx (b.trans a.symm)]
      exact same.trans hx.2
    have iff : D.edge x ∈ S ↔ D.edge x ∈ R :=
      ⟨fun k => by_contra fun n => g ⟨k,n⟩,fun p => w.sub p⟩
    have m : D.mate S x = D.mate R x := by simp only [mate,iff]
    rw [← m,D.place_mate]
    exact hx.2
  have m (x) : f (D.mate R x) = f x := propext
    ⟨fun h => by simpa only [D.mate_mate] using stay _ h,stay x⟩
  obtain ⟨j,g,atx,diff⟩ := w.another _ (w.ends _ e.1 e.2) (D.place R (D.a i))
  have he := D.place_constant f m (fun _ => by simp [f]) atx
  have hit : f j := Eq.mpr he ⟨rfl,rfl⟩
  exact diff (none _ g hit.2 atx)

end Web

#print axioms Web
#print axioms exit_new
#print axioms Web.appears
#print axioms Web.twice
#print axioms Web.opposite
#print axioms Web.next

end GNRS.Vortex.FlagMap
