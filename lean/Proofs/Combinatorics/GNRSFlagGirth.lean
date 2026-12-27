import Proofs.Combinatorics.GNRSFlagSides

/-!
# At least three sides, or four in the bipartite case

Count flags with multiplicity along a boundary. A visit to a
vertex of a simple test graph of minimum degree two provides
at least two such flags. Find three distinct vertices from two
consecutive sides. A two-coloring forces another vertex by also
looking past the other end of the first side.
-/

noncomputable section
open scoped Classical
namespace GNRS.Vortex.FlagMap
open Finset

variable {W I : Type*} [Fintype I] {G : SimpleGraph W} (D : FlagMap G I)
  {R S : Set (Sym2 W)} {K : Set (D.boundary R)} {z : D.boundary S} {i : I}

/-- All flags of additional edges. -/
def added (R S : Set (Sym2 W)) : Finset I :=
  univ.filter fun i => D.edge i ∈ S \ R

/-- Those flags on one final boundary. -/
def sideFlags (R : Set (Sym2 W)) (z : D.boundary S) : Finset I :=
  (D.added R S).filter fun i => D.place S i = z

/-- Old vertex labels represented by flags on this boundary. -/
def visits (R : Set (Sym2 W)) (z : D.boundary S) : Finset (D.boundary R) :=
  (D.sideFlags R z).image (D.place R)

lemma mem_added : i ∈ D.added R S ↔ D.edge i ∈ S \ R := by simp [added]

lemma mem_side : i ∈ D.sideFlags R z ↔ D.edge i ∈ S \ R ∧ D.place S i = z := by
  simp [sideFlags,mem_added]

lemma side_ends (he : D.edge i ∈ S \ R) (hi : D.place S i = z) :
    D.place R i ∈ D.visits R z ∧ D.place R (D.a i) ∈ D.visits R z := by
  refine ⟨mem_image_of_mem _ (D.mem_side.mpr ⟨he,hi⟩), mem_image_of_mem _ ?_⟩
  exact D.mem_side.mpr ⟨by rwa [D.edge_a],(D.place_a he.1).trans hi⟩

namespace Web
variable {D} (w : D.Web R S K)
include w

lemma double (z : D.boundary S) :
    2 * (D.visits R z).card ≤ (D.sideFlags R z).card := by
  rw [card_eq_sum_card_image (D.place R) (D.sideFlags R z)]
  change 2 * (D.visits R z).card ≤ ∑ v ∈ D.visits R z, _
  rw [mul_comm,← smul_eq_mul,← sum_const]
  apply sum_le_sum
  intro v hv
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
  obtain ⟨e,eq⟩ := D.mem_side.mp hi
  obtain ⟨j,ne,same,atx,g⟩ := w.twice e
  have hj := D.mem_side.mpr ⟨g,same.trans eq⟩
  exact one_lt_card.mpr ⟨j,mem_filter.mpr ⟨hj,atx⟩,i,mem_filter.mpr ⟨hi,rfl⟩,ne⟩

/-- At either end find a third vertex. -/
lemma third (e : D.edge i ∈ S \ R) (eq : D.place S i = z) :
    ∃ j, D.edge j ∈ S \ R ∧ D.place R j = D.place R i ∧
      D.place R (D.a j) ∈ D.visits R z ∧ D.place R (D.a j) ≠ D.place R i ∧
      D.place R (D.a j) ≠ D.place R (D.a i) := by
  obtain ⟨j,f,h,x,y⟩ := w.next e
  exact ⟨j,f,x,(D.side_ends f (h.trans eq)).2,(w.loopless j f).trans_eq x,y⟩

/-- Even when a vertex is revisited, there are at least three
distinct labels on this component. -/
lemma three (hz : z ∈ D.touched S K) : 3 ≤ (D.visits R z).card := by
  obtain ⟨i,e,eq⟩ := w.appears hz
  obtain ⟨j,_,_,v,ne,y⟩ := w.third e eq
  have u := D.side_ends e eq
  let T : Finset (D.boundary R) := {D.place R (D.a j),D.place R (D.a i),D.place R i}
  have s : T ⊆ D.visits R z := by
    exact insert_subset_iff.mpr ⟨v,insert_subset_iff.mpr ⟨u.2,singleton_subset_iff.mpr u.1⟩⟩
  have c : T.card = 3 := by
    unfold T
    rw [card_insert_of_notMem (by simp [ne,y]),card_pair (w.loopless _ e)]
  exact c ▸ card_le_card s

/-- In a bipartite test graph the two extra vertices have
different colors, so at least four vertices occur. -/
lemma four (hz : z ∈ D.touched S K)
    (color : D.boundary R → Bool)
    (diff : ∀ i, D.edge i ∈ S \ R → color (D.place R i) ≠ color (D.place R (D.a i))) :
    4 ≤ (D.visits R z).card := by
  obtain ⟨i,e,eq⟩ := w.appears hz
  obtain ⟨j,f,hj,v,ne,y⟩ := w.third e eq
  have g : D.edge (D.a i) ∈ S \ R := by rwa [D.edge_a]
  obtain ⟨k,h,hk,u,x,l⟩ := w.third g ((D.place_a e.1).trans eq)
  rw [D.aa] at l
  have sep : D.place R (D.a k) ≠ D.place R (D.a j) := by
    intro same
    have a := diff i e
    have b := diff j f
    have c := diff k h
    rw [hj] at b
    rw [hk,same] at c
    cases q : color (D.place R (D.a j)) <;> simp [q] at b c <;> simp [b,c] at a
  have d := D.side_ends e eq
  let T : Finset (D.boundary R) :=
    {D.place R (D.a k),D.place R (D.a j),D.place R (D.a i),D.place R i}
  have sub : T ⊆ D.visits R z :=
    insert_subset_iff.mpr ⟨u,insert_subset_iff.mpr ⟨v,
      insert_subset_iff.mpr ⟨d.2,singleton_subset_iff.mpr d.1⟩⟩⟩
  have c : T.card = 4 := by
    unfold T
    rw [card_insert_of_notMem (by simp [sep,x,l]),
      card_insert_of_notMem (by simp [ne,y]),card_pair (w.loopless _ e)]
  exact c ▸ card_le_card sub

end Web

#print axioms mem_added
#print axioms mem_side
#print axioms side_ends
#print axioms Web.double
#print axioms Web.third
#print axioms Web.three
#print axioms Web.four

end GNRS.Vortex.FlagMap
