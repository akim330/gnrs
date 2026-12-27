import Proofs.Combinatorics.GNRSRoundPotential
import Proofs.Combinatorics.GNRSDepthBoundary
import Proofs.Combinatorics.GNRSDiscTrim

/-!
# Unit circulation of an oriented simple polygon

At a listed vertex the row of the circulation is outgoing minus
incoming. The third incidence lies on one of two sides as measured
by the alternating sign of three ranks. A polygon edge itself
has sign zero.
-/

noncomputable section
open scoped Classical
namespace GNRS.Round
open SimpleGraph Disc Column Spin Set

variable {V : Type*} {G H : SimpleGraph V}
  {x y z a b c d u v : V} {L M P Q : List V} {A B S T : Set V}


/-- An oriented simple cycle with actual edges in G. -/
structure Circuit (G : SimpleGraph V) (L : List V) : Prop where
  nd : L.Nodup
  long : 3 ≤ L.length
  edge : ∀ ⦃x y⦄, Next L x y → G.Adj x y

/-- The orientation of three incidences, independent of the cut. -/
def side (p s y : ℕ) := sign p s + (sign s y - sign p y)

lemma same_left (p s : ℕ) : side p s p = 0 := by
  rw [side,sign_self,sign_swap s p]
  ring

lemma same_right (p s : ℕ) : side p s s = 0 := by
  rw [side,sign_self]
  ring

lemma swap (p s y : ℕ) : side y s p = -side p s y := by
  rw [side,side,sign_swap y s,sign_swap s p,sign_swap y p]
  ring

lemma nonzero {p s y : ℕ} (ps : p ≠ s) (py : p ≠ y) (sy : s ≠ y) :
    side p s y = 1 ∨ side p s y = -1 := by
  unfold side sign
  split_ifs <;> omega

def loop (L : List V) (x y : V) : ℤ :=
  (if Next L x y then 1 else 0) - (if Next L y x then 1 else 0)

lemma off (hx : x ∉ L) : loop L x = 0 := by
  funext y
  simp [loop,show ¬Next L x y from fun e => hx e.left,show ¬Next L y x from fun e => hx e.right]

namespace Circuit

variable (C : Circuit G L)
include C

lemma adjacent (hx : x ∈ L) : ∃ p s, Next L p x ∧ Next L x s := by
  obtain ⟨p,hp⟩ := Next.incoming (le_trans (by decide : 2 ≤ 3) C.long) hx
  obtain ⟨s,hs⟩ := Next.out (le_trans (by decide : 2 ≤ 3) C.long) hx
  exact ⟨p,s,hp,hs⟩

lemma row (p : Next L a x) (s : Next L x b) :
    loop L x = fun y => pulse b y - pulse a y := by
  funext y
  have l : Next L y x ↔ y = a := ⟨fun q => q.pred p C.nd,fun e => e.symm ▸ p⟩
  have r : Next L x y ↔ y = b := ⟨fun q => q.succ s C.nd,fun e => e.symm ▸ s⟩
  simp only [loop,pulse,l,r]

lemma circulation [Fintype V] : Circulation G (loop L) := by
  refine ⟨?_,?_,?_⟩
  · intro x y
    unfold loop
    ring
  · intro x y bad
    have l : ¬Next L x y := fun h => bad (C.edge h)
    have r : ¬Next L y x := fun h => bad (C.edge h).symm
    simp [loop,l,r]
  intro x
  by_cases hx : x ∈ L
  · obtain ⟨p,s,l,r⟩ := C.adjacent hx
    simp [C.row l r,Finset.sum_sub_distrib]
  simp [off hx]

lemma connected : (G.induce (nodes L)).Connected := by
  apply chain_connected
  · apply List.isChain_iff_forall_rel_of_append_cons_cons.mpr
    intro x y l r e
    exact C.edge (Step.next ⟨_,_,e⟩)
  intro h
  have long := C.long
  simp [h] at long

lemma change [Fintype V] (D : Rotation G)
    (p : Next L a x) (s : Next L x b) (e : G.Adj x y)
    (l : y ≠ a) (r : y ≠ b) :
    let z := side (D.rank x a) (D.rank x b) (D.rank x y)
    z = 1 ∨ z = -1 := by
  have ab : a ≠ b := fun h => p.asymm C.nd C.long (h.symm ▸ s)
  have inj := D.inj x
  exact nonzero (fun h => ab (inj (C.edge p).symm (C.edge s) h))
    (fun h => l (inj e (C.edge p).symm h.symm)) (fun h => r (inj e (C.edge s) h.symm))


#print axioms adjacent
#print axioms row
#print axioms circulation
#print axioms connected
#print axioms change

end Circuit
#print axioms Circuit
#print axioms side
#print axioms same_left
#print axioms same_right
#print axioms swap
#print axioms nonzero
#print axioms loop
#print axioms off
end GNRS.Round
