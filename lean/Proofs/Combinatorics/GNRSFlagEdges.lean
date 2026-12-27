import Proofs.Combinatorics.GNRSFlagGirth

/-!
# Edge bounds in a planar complement

Sum the numbers of added flags by final boundary component. Each
added edge supplies only four flags. Each touched component uses at
least six, or at least eight in the presence of a two-coloring.
Together with the local Euler inequality these prove the familiar
edge bounds without assuming a planar graph library.
-/

noncomputable section
open scoped Classical
namespace GNRS.Vortex.FlagMap
open Finset

variable {W I : Type*} [Finite W] {G : SimpleGraph W} (D : FlagMap G I)
  {R S : Set (Sym2 W)} {K : Set (D.boundary R)}

section Flags
variable [Fintype I]

/-- A count by underlying edges. Every fiber lies in a four-element
set by the opposite-side and opposite-end moves. -/
lemma flag_bound (R S : Set (Sym2 W)) :
    (D.added R S).card ≤ 4 * (S \ R).ncard := by
  let := Fintype.ofFinite W
  have maps : (↑(D.added R S) : Set I).MapsTo D.edge (S \ R).toFinset :=
    fun i h => Set.mem_toFinset.mpr (D.mem_added.mp h)
  rw [card_eq_sum_card_fiberwise maps,Set.ncard_eq_toFinset_card',mul_comm,← smul_eq_mul,← sum_const]
  apply sum_le_sum
  intro e _
  rcases ((D.added R S).filter fun i => D.edge i = e).eq_empty_or_nonempty with h | ⟨i,hi⟩
  · rw [h]
    exact Nat.zero_le _
  let U : Finset I := {i,D.b i,D.a i,D.b (D.a i)}
  have card : U.card ≤ 4 := by
    unfold U
    apply (card_insert_le _ _).trans
    apply Nat.add_le_add_right
    apply (card_insert_le _ _).trans
    apply Nat.add_le_add_right
    exact card_le_two
  apply le_trans _ card
  apply card_le_card
  intro j hj
  simp only [U,mem_insert,mem_singleton]
  exact D.same_edge ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)

/-- Count the same flags by boundary, using that every vertex
represented on a boundary supplies at least two flags. -/
lemma Web.sides {D : FlagMap G I} {K : Set (D.boundary R)} (w : D.Web R S K) (g : ℕ)
    (large : ∀ z ∈ D.touched S K, g ≤ (D.visits R z).card) :
    g * (D.touched S K).ncard ≤ 2 * (S \ R).ncard := by
  let := Fintype.ofFinite (D.boundary S)
  have maps : (↑(D.added R S) : Set I).MapsTo (D.place S) (D.touched S K).toFinset := by
    intro i hi
    have e := D.mem_added.mp hi
    exact Set.mem_toFinset.mpr ⟨i,rfl,w.ends i e.1 e.2⟩
  have bound : 2*g * (D.touched S K).ncard ≤ (D.added R S).card := by
    rw [card_eq_sum_card_fiberwise maps,Set.ncard_eq_toFinset_card',mul_comm,← smul_eq_mul,← sum_const]
    exact sum_le_sum (fun z hz => le_trans
      (Nat.mul_le_mul_left _ (large z (Set.mem_toFinset.mp hz))) (w.double _))
  have upper := D.flag_bound R S
  rw [mul_assoc] at bound
  omega

end Flags

namespace Web
variable [Finite I] {D} (w : D.Web R S K)
include w

/-- Three sides per face in a simple graph of minimum degree two. -/
theorem edges (gc : G.Connected) : (S \ R).ncard + 6 ≤ 3*K.ncard := by
  let := Fintype.ofFinite I
  have h := w.sides 3 (fun _ => w.three)
  have e := w.toTest.faces gc
  omega

/-- Four sides per face when the endpoints can be two-colored. -/
theorem bipartite_edges (gc : G.Connected) (color : D.boundary R → Bool)
    (diff : ∀ i, D.edge i ∈ S \ R → color (D.place R i) ≠ color (D.place R (D.a i))) :
    (S \ R).ncard + 4 ≤ 2*K.ncard := by
  let := Fintype.ofFinite I
  have h := w.sides 4 (fun _ hz => w.four hz color diff)
  have e := w.toTest.faces gc
  omega

end Web

#print axioms flag_bound
#print axioms Web.sides
#print axioms Web.edges
#print axioms Web.bipartite_edges

end GNRS.Vortex.FlagMap
