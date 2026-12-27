import Proofs.Combinatorics.GNRSRoundAnnulus

/-!
# Four regions in an annulus

A signed boundary identity, with one common direction, suffices
to test coverage. A backwards dart of the outer rim fixes the
additive constant because no sector uses that dart.
-/
noncomputable section
open scoped Classical
namespace GNRS.Round
open SimpleGraph Disc Column Set

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {D : Rotation G}
  {x y z a b c d u v : V} {L M N O P Q W : List V} {A B S T : Set V}

namespace Sheet
variable (C : Sheet D S L) (H : Sheet D S O) (E : Sheet D S M) (F : Sheet D S N)

variable {I J : List V} (P₀ : Sheet D S I) (Q₀ : Sheet D S J)

/-- The two pairs together cover all sectors of the annulus. -/
def Four : Prop :=
  ∀ ⦃x y⦄, x ∈ S → y ∈ S → G.Adj x y →
    C.count x y = ((E.count x y + F.count x y) + (P₀.count x y + Q₀.count x y)) +
      H.count x y

lemma backward_zero (sub : E.arrows ⊆ C.arrows) (e : Next L y x) :
    E.count x y = 0 := by
  have m := C.inside e.right
  have n := C.inside e.left
  have t := (C.circuit.edge e).symm
  apply (E.dichotomy m t).resolve_right
  intro z
  have u : C.count x y = 2 :=
    (C.arrow_iff.mp (sub (show (x,y) ∈ E.arrows from E.arrow_iff.mpr ⟨t,m,n,z⟩))).2.2.2
  exact absurd u (by rw [C.backward e]; decide)

theorem four_of_loops (eq : loop L = ((loop M + loop N) + (loop I + loop J)) + loop O)
    (e : E.sign = C.sign) (f : F.sign = C.sign) (p : P₀.sign = C.sign)
    (q : Q₀.sign = C.sign) (h : H.sign = C.sign)
    (e₀ : E.arrows ⊆ C.arrows) (f₀ : F.arrows ⊆ C.arrows)
    (p₀ : P₀.arrows ⊆ C.arrows) (q₀ : Q₀.arrows ⊆ C.arrows)
    (h₀ : H.arrows ⊆ C.arrows) : C.Four H E F P₀ Q₀ := by
  obtain ⟨a,m⟩ := Disc.inhabited C.circuit.connected
  obtain ⟨b,_,t,_⟩ := C.circuit.adjacent m
  have base : C.count a b = ((E.count a b + F.count a b) + (P₀.count a b + Q₀.count a b)) +
      H.count a b := by
    rw [C.backward t,C.backward_zero E e₀ t,C.backward_zero F f₀ t,
      C.backward_zero P₀ p₀ t,C.backward_zero Q₀ q₀ t,C.backward_zero H h₀ t]
    norm_num
  intro x y u _ _
  have r := C.potential.compare (((E.potential.add F.potential).add
    (P₀.potential.add Q₀.potential)).add H.potential) eq C.conn (C.inside m) u y b
  simp only [Pi.add_apply] at r
  simp only [count,e,f,p,q,h,eq,Pi.add_apply] at base ⊢
  linear_combination base + C.sign * r

lemma Split.deep_sub {C : Sheet D S L} {H : Sheet D S O}
    {E : Sheet D S M} {F : Sheet D S N} (s : C.Split H E F) : H.arrows ⊆ C.arrows := by
  rintro ⟨x,y⟩ t
  obtain ⟨e,u,v,h⟩ := H.arrow_iff.mp t
  refine C.arrow_iff.mpr ⟨e,u,v,?_⟩
  have := s u v e
  have := E.dichotomy u e
  have := F.dichotomy u e
  have := C.dichotomy u e
  omega

#print axioms Four
#print axioms backward_zero
#print axioms four_of_loops
#print axioms Split.deep_sub

end Sheet
end GNRS.Round
