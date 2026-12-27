import Proofs.Combinatorics.GNRSRoundRectangle

/-!
# Consistent orientation across a pair of disjoint circuits

A path skipping one rectangular boundary goes from strictly
outside both old circuits to strictly inside both. Its endpoint
labels rule out the wrong sign for the second circuit. The
argument never imposes an orientation on a supplied rotation.
-/

noncomputable section
open scoped Classical
namespace GNRS.Round
open SimpleGraph Disc Column Set

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {D : Rotation G}
  {x y z a b c d u v : V} {L M N O P Q W : List V} {A B S T : Set V}

namespace Sheet
variable (C : Sheet D S L) (H : Sheet D S O) (E : Sheet D S M) (F : Sheet D S N)

/-- Comparison for the three summands. Here the sign of the
second old boundary H has deliberately not yet been used. -/
lemma balance (eq : loop L = (loop M + loop N) + loop O)
    (hu : u ∈ S) (hx : x ∈ S) (y v : V) :
    C.idx.color x y - (E.idx.color x y + F.idx.color x y + H.idx.color x y) =
    C.idx.color u v - (E.idx.color u v + F.idx.color u v + H.idx.color u v) := by
  exact C.potential.compare ((E.potential.add F.potential).add H.potential)
    eq C.conn hu hx y v

lemma height (m : x ∈ C.face) (k : x ∉ L) : C.idx.height x = C.sign :=
  m.2.resolve_left k

lemma outside (m : x ∈ S) (k : x ∉ C.face) : C.idx.height x = -C.sign := by
  have n : x ∉ L := fun h => k (C.rim h)
  have a : C.idx.height x ≠ C.sign := fun e => k ⟨m,.inr e⟩
  have := (C.level m).resolve_left n
  have := C.unit
  omega

lemma bounded (s : x ∈ S) (y : V) :
    -1 ≤ C.idx.color x y ∧ C.idx.color x y ≤ 1 := by
  by_cases m : x ∈ L
  · obtain ⟨a,b,p,q⟩ := C.circuit.adjacent m
    rw [C.idx.at_vertex p q]
    unfold side Spin.sign
    split_ifs <;> omega
  rw [C.idx.away m]
  have := (C.level s).resolve_left m
  omega

include E F in
/-- The extra path need miss only E. Its end vertices may lie
on the other rectangle. -/
theorem direction (eq : loop L = (loop M + loop N) + loop O)
    (route : Via G (S \ nodes M) u x)
    (outsideC : u ∉ C.face) (outsideH : u ∉ H.face)
    (insideC : x ∈ C.face \ nodes L) (insideH : x ∈ H.face \ nodes O) :
    H.sign = C.sign := by
  have s := route.start.1
  have t := route.finish.1
  have k := route.start.2
  have l := route.finish.2
  obtain ⟨A,sub,c,p,q⟩ := route
  have same := E.idx.along c (Set.disjoint_left.mpr fun _ h => (sub h).2) p q
  have b := C.balance H E F eq s t x u
  rw [C.idx.away insideC.2,H.idx.away insideH.2,
    C.idx.away (fun m => outsideC (C.rim m)),H.idx.away (fun m => outsideH (H.rim m)),
    E.idx.away k,E.idx.away l,C.height insideC.1 insideC.2,H.height insideH.1 insideH.2,
    C.outside s outsideC,H.outside s outsideH] at b
  have := F.bounded s u
  have := F.bounded t x
  have := C.unit
  have := H.unit
  omega

/-- Vanishing at one directed edge of a vertical seam fixes
the additive constant for every directed edge. -/
lemma annular_sum (eq : loop L = (loop M + loop N) + loop O)
    (e : E.sign = C.sign) (f : F.sign = C.sign) (g : H.sign = C.sign)
    (hu : u ∈ S)
    (base : C.count u v = E.count u v + F.count u v + H.count u v)
    (hx : x ∈ S) (y : V) :
    C.count x y = E.count x y + F.count x y + H.count x y := by
  have r := C.balance H E F eq hu hx y v
  simp only [count,e,f,g,eq,Pi.add_apply] at base ⊢
  linear_combination base + C.sign * r

#print axioms balance
#print axioms height
#print axioms outside
#print axioms bounded
#print axioms direction
#print axioms annular_sum

end Sheet
end GNRS.Round
