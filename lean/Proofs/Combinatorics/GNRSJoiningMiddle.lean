import Proofs.Combinatorics.GNRSJoiningLoop
import Proofs.Combinatorics.GNRSTilesBridge

/-!
# The middle strip between two deeper rows

The middle part of the strip is prolonged through the short sectors of the
two annuli. It then joins the inner rims of the two forks. The rim which
remains after gluing it is the inner rim of the ring around the strip.
-/

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph Disc Set Round Depth Depth.Strip List Column Flat Flat.Channel Flat.Channel.Fan

variable {V : Type*} [Fintype V] {G G' P : SimpleGraph V} {D : Column.Rotation G}
  {D' : Column.Rotation G'} {S S' T : Set V} {L O W L' O' W' Q R : List V}
  {p₀ p₁ p₂ p₃ a b c d : V} {C : Sheet D S L} {H : Sheet D S O} {C' : Sheet D' S' L'}
  {H' : Sheet D' S' O'}

namespace Fork
variable (f : Fork C H p₀ p₁ W) (f' : Fork C' H' p₂ p₃ W')

/-- The two sides of the prolonged strip, between the forks. -/
def right (b : V) (Q : List V) (c : V) : List V := f.after ++ b :: (Q ++ c :: f'.before)
def left (d : V) (R : List V) (a : V) : List V := f'.after ++ d :: (R ++ a :: f.before)

/-- The prolonged strip. -/
theorem bridge {F : Set (List V)} (disk : Disc.Patch P T (four a W b Q c W' d R) F)
    (one : f.near ∩ T = nodes (Depth.segment f.u f.middle f.v))
    (two' : T ∩ f'.near = nodes (Depth.segment f'.u f'.middle f'.v))
    (sep : Disjoint f.near f'.near) :
    Row (f.nearG ⊔ tile P T (four a W b Q c W' d R) ⊔ f'.nearG) (f.near ∪ T ∪ f'.near)
      f.i f.short f.j (Row.rail f.second.reverse f.v (f.right f' b Q c) f'.u f'.first)
      f'.i f'.short f'.j
      (Row.rail f'.second.reverse f'.v (f.left f' d R a) f.u f.first) := by
  -- Read the middle strip from the corners of the two mouths.
  have mid : Row (tile P T (four a W b Q c W' d R)) T f.u f.middle f.v (f.right f' b Q c)
      f'.u f'.middle f'.v (f.left f' d R a) := by
    refine Disk.reorder (Row.single disk) (.inl ?_)
    have e : four a W b Q c W' d R = four a (f.before ++ f.u :: (f.middle ++ f.v :: f.after))
        b Q c (f'.before ++ f'.u :: (f'.middle ++ f'.v :: f'.after)) d R :=
      congrArg₂ (fun x y => four a x b Q c y d R) f.mouth f'.mouth
    rw [e]
    have := List.isRotated_append (l := a :: f.before)
      (l' := f.u :: (f.middle ++ f.v :: (f.after ++ b :: (Q ++ c :: (f'.before ++
        f'.u :: (f'.middle ++ f'.v :: (f'.after ++ d :: R)))))))
    simpa [four,left,right] using this
  have low := f.row.quarter.quarter.reflect
  have top := f'.row.quarter.quarter.reflect
  simp only [reverse_reverse] at low top
  exact Row.bridge low mid top one two' sep

/-- The rim left by the prolonged strip runs along both long sectors and
both cuts of the strip. -/
theorem rim_same : Surface.Same (two c (f'.far ++ d :: (R ++ a :: f.far)) b Q)
    (four f.j f.long f.i (Row.rail f'.second.reverse f'.v (f.left f' d R a) f.u
      f.first).reverse f'.j f'.long f'.i
      (Row.rail f.second.reverse f.v (f.right f' b Q c) f'.u f'.first).reverse) := by
  refine .inr ?_
  have := List.isRotated_append
    (l := Q.reverse ++ b :: (f.after.reverse ++ f.v :: f.second))
    (l' := f.j :: (f.long ++ f.i :: (f.first.reverse ++ f.u :: (f.before.reverse ++
      a :: (R.reverse ++ d :: (f'.after.reverse ++ f'.v :: (f'.second ++ f'.j ::
        (f'.long ++ f'.i :: (f'.first.reverse ++ f'.u :: (f'.before.reverse ++ [c]))))))))))
  simpa [two,four,far,left,right,Row.rail] using this

end Fork

#print axioms Fork.bridge
#print axioms Fork.rim_same
end GNRS.Tiles
