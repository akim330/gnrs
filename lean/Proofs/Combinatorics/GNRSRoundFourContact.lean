import Proofs.Combinatorics.GNRSRoundFourCover

/-!
# Common boundaries of consecutive sectors

No common vertex can be internal to either disk. At an internal
vertex the first disk already uses both directed incidences of
every edge on the connected support.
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

namespace Four
variable {C H E F P₀ Q₀} (w : C.Four H E F P₀ Q₀)
include w

theorem roll : C.Four H F P₀ Q₀ E := by
  intro x y u v e
  rw [w u v e]
  ring

theorem apart : Disjoint E.arrows F.arrows := by
  refine Set.disjoint_left.mpr ?_
  rintro ⟨x,y⟩ r s
  obtain ⟨e,u,v,h⟩ := E.arrow_iff.mp r
  have := (F.arrow_iff.mp s).2.2.2
  have := w u v e
  have := C.dichotomy u e
  have := P₀.dichotomy u e
  have := Q₀.dichotomy u e
  have := H.dichotomy u e
  omega

theorem meet : E.face ∩ F.face = nodes M ∩ nodes N :=
  Set.Subset.antisymm
    (fun _ h => ⟨E.disjoint_contact F w.apart h.1 h.2,
      F.disjoint_contact E w.apart.symm h.2 h.1⟩)
    (fun _ h => ⟨E.rim h.1,F.rim h.2⟩)

#print axioms roll
#print axioms apart
#print axioms meet

end Four

open Depth.Strip List

namespace Cuts
variable {C H} {U X Y : List V} (r : C.Cuts H a b c d U W X Y P Q)
include r

/-- The common direction is the only nonlocal input to
splitting on any prescribed pair of radial paths. -/
theorem split_of_sign (h : H.sign = C.sign) :
    C.Split H r.sheet r.flip.sheet := by
  have ne : a ≠ c := fun e => Set.disjoint_left.mp r.sep r.top (e.symm ▸ r.bottom)
  obtain ⟨y,s⟩ := Step.out r.left.line.start r.left.line.last ne
  exact fun _ _ m _ _ => C.annular_sum H r.sheet r.flip.sheet r.loop_eq
    rfl rfl h (C.inside r.top) (r.seam_step s) m _

#print axioms split_of_sign

end Cuts
end Sheet
end GNRS.Round
