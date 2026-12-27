import Proofs.Combinatorics.GNRSFlagPlane

/-!
# A loop separates its two sides in a spherical complement

Take a plane flag map after some contractions. Inserting an unused
edge whose endpoints are already together must increase the boundary
count, by the Euler bound with the original boundary labels. Hence
the two flags on one end of that edge lie in different components
after the switch. Also, an insertion joining distinct components
leaves any third component separate from their union.
-/

noncomputable section
open scoped Classical
namespace GNRS.Vortex.FlagMap
open SimpleGraph

variable {W I : Type*} {G : SimpleGraph W} {D : FlagMap G I}
  {R S : Set (Sym2 W)} {i j k : I}

namespace Switch
variable (s : D.Switch R S i)

include s in
/-- A label on the old boundary classes remains constant after a
switch if it agrees on the pair of classes affected by that switch. -/
lemma transfer {L : Sort*} (g : D.boundary R → L)
    (he : g (D.place R i) = g (D.place R (D.mate S i)))
    (h : D.place S j = D.place S k) : g (D.place R j) = g (D.place R k) := by
  apply D.place_constant (g ∘ D.place R) _ _ h
  · intro x
    simp only [Function.comp_apply]
    rcases s.names x with e | ⟨e, e'⟩ | ⟨e, e'⟩
    · rw [e]
    · rw [e, e', he]
    · rw [e, e', he]
  · intro x
    simp

include s in
/-- A component different from both affected components cannot
be merged with a vertex outside it by this single switch. -/
lemma separate (h₁ : D.place R j ≠ D.place R i)
    (h₂ : D.place R j ≠ D.place R (D.mate S i)) (hne : D.place R j ≠ D.place R k) :
    D.place S j ≠ D.place S k := by
  intro h
  have e := s.transfer (fun z => D.place R j = z) (by simp [h₁, h₂]) h
  exact hne (e.mp rfl)

end Switch

namespace Plane

variable [Finite I] [Finite W] (p : D.Plane R)
include p

/-- A self-attachment increases the boundary count. The labels of
all old components are still compatible with the added edge. -/
lemma increase (gc : G.Connected) (out : D.edge i ∉ R)
    (he : D.place R i = D.place R (D.a i)) :
    Nat.card (D.boundary R) + 1 ≤ Nat.card (D.boundary (insert (D.edge i) R)) := by
  have h := D.euler_bound gc (Set.insert_subset (D.edge_mem i) p.inside)
    (p.respects.attach i he.symm)
  rw [Set.ncard_insert_of_notMem out, (D.place_onto R).range_eq, Set.ncard_univ] at h
  have prev := p.euler
  omega

/-- If the two incident flags were still together, every old
matching step would preserve its new component. The quotient size
could then only decrease. -/
theorem divide (gc : G.Connected) (out : D.edge i ∉ R)
    (he : D.place R i = D.place R (D.a i)) :
    D.place (insert (D.edge i) R) i ≠ D.place (insert (D.edge i) R) (D.b i) := by
  intro e
  let S := insert (D.edge i) R
  have same : D.place S i = D.place S (D.mate R i) := by
    rw [D.mate_out out]
    exact e
  have hm (x : I) : D.place S (D.mate R x) = D.place S x := by
    rcases (D.insert_switch out).symm.names x with h | ⟨h, h'⟩ | ⟨h, h'⟩
    · exact h
    · exact h.trans (same.trans h'.symm)
    · exact h.trans (same.symm.trans h'.symm)
  have le := D.read_le (D.place_onto S) hm (D.place_c _)
  have gt := p.increase gc out he
  exact Nat.not_succ_le_self _ (gt.trans le)

#print axioms Switch.transfer
#print axioms Switch.separate
#print axioms increase
#print axioms divide

end Plane
end GNRS.Vortex.FlagMap
