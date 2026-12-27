import Proofs.Combinatorics.GNRSSurgeryState
import Proofs.Combinatorics.GNRSRotateActive
import Proofs.Combinatorics.GNRSGrowPlace
import Proofs.Combinatorics.GNRSGrowRank

/-!
# Small patterns in normal form inside one cell

A pattern realized at row r of a cell has a subpattern of bounded size.
Rotate the marked sites in the rows after r until the pattern is read
from the first column. This is done separately for successive surface
patterns, nested crosses and leaps. The number of rows used depends only
on the size of the pattern.
-/

noncomputable section
open scoped Classical
namespace GNRS.Tiles.Active
open SimpleGraph Disc Column Depth Depth.Surface Round Flat Steiner Bend Rotate

universe u
variable {V : Type u} [Fintype V] {E : SimpleGraph V} {M : List V} {T Z : Set V}
  {n d m r r' g κ q k t : ℕ} {a : Active E T Z M n d} {Q Q' : Family n → Prop}

/-- Pass to a subpattern without changing the row. -/
theorem Routed.shrink (h : a.Routed r Q)
    (sub : ∀ F, Matching F → Q F → ∃ F' ⊆ F, Q' F') : a.Routed r Q' := by
  obtain ⟨D,c,l,o,F,B,mat,hq,p⟩ := h
  obtain ⟨F',s,hq'⟩ := sub F mat hq
  exact ⟨D,c,l,o,F',B,mat.mono s,hq',p.mono s⟩

/-- The two notions of a marked site agree. -/
theorem mem_sites_iff {F : Family n} {x : Fin n} : x ∈ sites F ↔ Marked F x := by
  simp [sites,Marked]

theorem sites_marks (F : Family n) : sites F = marks F := by
  ext x
  rw [mem_sites_iff,mem_marks]

/-- An order preserving relabelling is a rotation. -/
theorem turns_of_rides {F : Family n} {τ : Fin n → Fin n} {u v : Fin n} (h : Rides F τ u v) :
    Turns (sites F : Set (Fin n)) τ :=
  ⟨u,v,fun i hi j hj => h i j (mem_sites_iff.mp hi) (mem_sites_iff.mp hj)⟩

/-- From the first column, the clock is the index. -/
theorem zero_clock (pos : 0 < n) : StrictMono (clock (⟨0,pos⟩ : Fin n) ∘ id) := by
  intro i j ij
  simpa [clock,Fin.le_def] using ij

/-- A family with c chords marks at most 2c sites. -/
theorem few_sites {F : Family n} (mat : Matching F) {c : ℕ} (hc : F.card ≤ c)
    (few : 2*c ≤ m) : (sites F).card ≤ m := by
  rw [sites_marks]
  have := mat.marks_card
  omega

/-- A sequence of surface patterns can be read from the first column. -/
theorem Routed.thick (h : a.Routed r (Thick κ g)) (pos : 0 < n) (few : 4*κ*g ≤ m)
    (wide : 2*m ≤ n) (hr : 1 ≤ r) (long : r+rotateDepth m ≤ r') (rd : r' < d) :
    a.Routed r' fun F => Nonempty (Successive F ⟨0,pos⟩ g κ) := by
  have small : a.Routed r fun F => Thick κ g F ∧ F.card ≤ 2*κ*g :=
    h.shrink fun F _ ⟨_,⟨A⟩⟩ => by
      obtain ⟨F',s,A',c⟩ := A.small
      exact ⟨F',s,⟨_,A'⟩,c⟩
  refine small.rotate wide hr long rd fun F mat ⟨⟨o,⟨A⟩⟩,c⟩ => ?_
  have fs : (sites F).card ≤ m := few_sites mat c (by linarith)
  obtain ⟨τ,h,_,A'⟩ := A.place id ⟨0,pos⟩ (zero_clock pos)
    (by rw [← sites_marks]; omega)
  exact ⟨fs,τ,turns_of_rides h,A'⟩

/-- Nested crosses can be read from the first column. -/
theorem Routed.nested (h : a.Routed r (Nested · q)) (pos : 0 < n) (few : 4*q ≤ m)
    (wide : 2*m ≤ n) (hr : 1 ≤ r) (long : r+rotateDepth m ≤ r') (rd : r' < d) :
    a.Routed r' fun F => ∃ A : CrossPairs F ⟨0,pos⟩ q,
      ∀ i j, i < j → clock ⟨0,pos⟩ (A.d j) < clock ⟨0,pos⟩ (A.c i) := by
  have small : a.Routed r fun F => Nested F q ∧ F.card ≤ 2*q :=
    h.shrink fun F _ hq => hq.small
  refine small.rotate wide hr long rd fun F mat ⟨hq,c⟩ => ?_
  have fs : (sites F).card ≤ m := few_sites mat c (by omega)
  obtain ⟨τ,⟨o,h⟩,_,A'⟩ := hq.place id ⟨0,pos⟩ (zero_clock pos)
    (by rw [← sites_marks]; omega)
  exact ⟨fs,τ,turns_of_rides h,A'⟩

/-- The base of a leap can be put in nested order from the first column.
The family then consists of the leap only. -/
theorem Routed.leap (h : a.Routed r (Leaping t k)) (pos : 0 < n) (few : 4*k*t+2*k ≤ m)
    (wide : 2*m ≤ n) (hr : 1 ≤ r) (long : r+rotateDepth m ≤ r') (rd : r' < d) :
    a.Routed r' fun F => ∃ A B : Family n, F = A ∪ B ∧ Lined A ⟨0,pos⟩ ∧ Leap A B k t := by
  have small : a.Routed r fun F => (∃ A B, F = A ∪ B ∧ Leap A B k t) ∧ F.card ≤ 2*k*t+k :=
    h.shrink fun F _ ⟨A,B,sa,sb,lp⟩ => by
      obtain ⟨A',s,lp',c⟩ := lp.small
      refine ⟨A' ∪ B,Finset.union_subset (s.trans sa) sb,⟨A',B,rfl,lp'⟩,?_⟩
      have := Finset.card_union_le A' B
      have := lp.card
      omega
  refine small.rotate wide hr long rd fun F mat ⟨⟨A,B,eq,lp⟩,c⟩ => ?_
  have fs : (sites F).card ≤ m := few_sites mat c (by linarith)
  subst eq
  obtain ⟨τ,⟨o,h⟩,_,line,lp'⟩ := lp.place id ⟨0,pos⟩ (zero_clock pos)
    (by rw [← sites_marks]; omega)
  exact ⟨fs,τ,turns_of_rides h,_,_,Finset.image_union _ _,line,lp'⟩

#print axioms Routed.shrink
#print axioms turns_of_rides
#print axioms few_sites
#print axioms Routed.thick
#print axioms Routed.nested
#print axioms Routed.leap

end GNRS.Tiles.Active
