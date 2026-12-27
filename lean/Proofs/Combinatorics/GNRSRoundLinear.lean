import Proofs.Combinatorics.GNRSRoundSheet
import Proofs.Combinatorics.GNRSColumnGeometrySpin

/-!
# Linearity of directed counts up to an additive constant

The difference between two local comparisons is linear in the
testing circulation. Comparing different sums of circuits thus
leaves a constant on each connected component. One common edge
on a proposed cut determines the constant on every edge.
-/

noncomputable section
open scoped Classical
namespace GNRS.Round
open SimpleGraph Disc Column Set

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {D : Rotation G}
  {x y z a b c d u v : V} {L M N O P Q W : List V} {A B S T : Set V}

open Spin

/-- The symmetric part of the integer labeling attached to a flow.
Only differences at a fixed vertex enter its specification. -/
structure Potential (D : Rotation G) (f w : V → V → ℤ) : Prop where
  symm : ∀ ⦃x y⦄, G.Adj x y → w x y = w y x
  local_diff : ∀ x y z, w x y - w x z =
    pair (D.rank x) (f x) (pulse y) - pair (D.rank x) (f x) (pulse z)

namespace Potential

variable {f g r s : V → V → ℤ}

theorem add (p : Potential D f r) (q : Potential D g s) :
    Potential D (f+g) (r+s) := by
  refine ⟨fun x y e => ?_,fun x y z => ?_⟩
  · simp only [Pi.add_apply,p.symm e,q.symm e]
  change (r x y + s x y) - (r x z + s x z) =
    pair _ (f x + g x) _ - pair _ (f x + g x) _
  rw [pair_add_left,pair_add_left]
  have := p.local_diff x y z
  have := q.local_diff x y z
  omega

/-- Compare two flows known to be equal. It suffices to fix
the difference of their comparison functions at a single dart. -/
theorem compare (p : Potential D f r) (q : Potential D g s)
    (eq : f = g) (conn : (G.induce S).Connected) (hu : u ∈ S)
    (hx : x ∈ S) (y v : V) : r x y - s x y = r u v - s u v := by
  subst g
  have same (i j k : V) : r i k - s i k = r i j - s i j := by
    have a := p.local_diff i j k
    have b := q.local_diff i j k
    omega
  apply propagate (P := fun i => ∀ k, r i k - s i k = r u v - s u v)
    conn hu (same u v) _ hx y
  intro i _ j _ e a k
  rw [same j i k,p.symm e.symm,q.symm e.symm]
  exact a j

theorem from_index (c : Circuit G L) (I : Indexing D L) :
    Potential D (loop L) I.color := by
  refine ⟨fun _ _ e => I.symm e,?_⟩
  intro x y z
  by_cases m : x ∈ L
  · obtain ⟨a,b,p,n⟩ := c.adjacent m
    rw [I.at_vertex p n,I.at_vertex p n,c.row p n]
    simp only [side,sub_left,pair_pulse]
    ring
  rw [I.away m,I.away m,off m]
  simp [pair]

end Potential

namespace Sheet

variable (C : Sheet D S L) (E : Sheet D S M) (F : Sheet D S N) (H : Sheet D S O)

lemma potential : Potential D (loop L) C.idx.color := .from_index C.circuit C.idx

lemma sum (eq : loop L = loop M + loop N) (e : E.sign = C.sign)
    (f : F.sign = C.sign) (hu : u ∈ S)
    (base : C.count u v = E.count u v + F.count u v) (hx : x ∈ S) (y : V) :
    C.count x y = E.count x y + F.count x y := by
  have r := C.potential.compare (E.potential.add F.potential) eq C.conn hu hx y v
  simp only [count,e,f,eq,Pi.add_apply] at r base ⊢
  linear_combination base + C.sign * r

/-- Includes both the annulus and the two sectors into
which it is cut. -/
lemma sum_four (eq : loop L + loop O = loop M + loop N) (e : E.sign = C.sign)
    (f : F.sign = C.sign) (h : H.sign = C.sign)
    (hu : u ∈ S) (hx : x ∈ S) (y v : V) :
    C.count x y + H.count x y - (E.count x y + F.count x y) =
    C.count u v + H.count u v - (E.count u v + F.count u v) := by
  have r := (C.potential.add H.potential).compare (E.potential.add F.potential)
    eq C.conn hu hx y v
  have a := congrFun (congrFun eq x) y
  have b := congrFun (congrFun eq u) v
  simp only [count,e,f,h,Pi.add_apply] at r a b ⊢
  linear_combination C.sign * r + a - b

#print axioms Potential
#print axioms Potential.add
#print axioms Potential.compare
#print axioms Potential.from_index
#print axioms potential
#print axioms sum
#print axioms sum_four

end Sheet
end GNRS.Round
