import Proofs.Combinatorics.GNRSRoundFourContact

/-!
# Four radial cuts in cyclic order

The paths may be arbitrary subdivisions, and the same four paths
are used for every division. Opposite arcs are allowed to have
different lengths on the two circuits.
-/
noncomputable section
open scoped Classical
namespace GNRS.Round
open SimpleGraph Disc Column Set

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {D : Rotation G}
  {x y z a b c d u v : V} {L M N O P Q W U X Y : List V} {A B S T : Set V}

open Depth Depth.Strip List
namespace Sheet

variable {C : Sheet D S L} {H : Sheet D S O}

variable {e f g h : V} {I J K R T B₀ : List V}

omit [Fintype V] in
lemma roll_four : four a U b M c N d W ~r four b M c N d W a U := by
  simpa [four] using (List.isRotated_append (l := a :: U)
    (l' := b :: (M ++ c :: (N ++ d :: W))))

/-- Four consecutive sectors. The extra disjointness relations
between opposite paths will exclude contacts across sectors. -/
structure Sectors (C : Sheet D S L) (H : Sheet D S O)
    (a b c d e f g h : V) (U M N W X I J Y P Q R T : List V) : Prop where
  outer : L ~r four a U b M c N d W
  inner : O ~r four e X f I g J h Y
  back : nodes O ⊆ C.face
  front : Disjoint (nodes L) H.face
  sign : H.sign = C.sign
  first : C.Radial H a e P
  second : C.Radial H b f Q
  third : C.Radial H c g R
  fourth : C.Radial H d h T
  pq : Disjoint (nodes P) (nodes Q)
  qr : Disjoint (nodes Q) (nodes R)
  rt : Disjoint (nodes R) (nodes T)
  tp : Disjoint (nodes T) (nodes P)
  pr : Disjoint (nodes P) (nodes R)
  qt : Disjoint (nodes Q) (nodes T)

namespace Sectors
variable (w : C.Sectors H a b c d e f g h U M N W X I J Y P Q R T)
include w

lemma roll : C.Sectors H b c d a f g h e M N W U I J Y X Q R T P :=
  ⟨w.outer.trans roll_four,w.inner.trans roll_four,w.back,w.front,w.sign,
    w.second,w.third,w.fourth,w.first,w.qr,w.rt,w.tp,w.pq,w.qt,w.pr.symm⟩

lemma cut :
    C.Cuts H a b e f U (M ++ c :: (N ++ d :: W)) X (I ++ g :: (J ++ h :: Y)) P Q :=
  ⟨w.outer,w.inner,w.back,w.front,w.first,w.second,w.pq⟩

lemma split : C.Split H w.cut.sheet w.cut.flip.sheet := w.cut.split_of_sign w.sign

lemma loops :
    loop L = ((loop (four a U b Q f X.reverse e P.reverse) +
      loop (four b M c R g I.reverse f Q.reverse)) +
      (loop (four c N d T h J.reverse g R.reverse) +
      loop (four d W a P e Y.reverse h T.reverse))) + loop O := by
  rw [loop_rotate w.outer,loop_rotate w.inner]
  funext i j
  simp only [Pi.add_apply,loop_four (w.outer.nodup_iff.mp C.circuit.nd),
    loop_four (w.inner.nodup_iff.mp H.circuit.nd),loop_four w.cut.nd,
    loop_four w.roll.cut.nd,loop_four w.roll.roll.cut.nd,loop_four w.roll.roll.roll.cut.nd,
    chain_flip]
  ring

theorem four_cover : C.Four H w.cut.sheet w.roll.cut.sheet w.roll.roll.cut.sheet
    w.roll.roll.roll.cut.sheet :=
  C.four_of_loops H _ _ _ _ w.loops rfl rfl rfl rfl w.sign w.split.sub
    w.roll.split.sub w.roll.roll.split.sub w.roll.roll.roll.split.sub w.split.deep_sub

#print axioms roll_four
#print axioms Sectors
#print axioms roll
#print axioms cut
#print axioms split
#print axioms loops
#print axioms four_cover

end Sectors
end Sheet
end GNRS.Round
