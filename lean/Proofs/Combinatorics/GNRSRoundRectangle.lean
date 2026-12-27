import Proofs.Combinatorics.GNRSRoundPatch

/-!
# Signed boundaries of rectangles between two circuits

The two vertical paths cancel in the sum of the two rectangular
boundaries. The top and bottom circuits appear with opposite signs.
This calculation uses lists, so it preserves subdivisions of any
of the four sides.
-/

noncomputable section
open scoped Classical
namespace GNRS.Round
open SimpleGraph Disc Depth Depth.Strip List

variable {V : Type*} {G : SimpleGraph V}
  {x y z a b c d : V} {L M N O P Q U W A B : List V}

lemma chain_split (nd : ((a :: U) ++ b :: M).Nodup) :
    chain (Depth.segment a (U ++ b :: M) c) x y =
    chain (Depth.segment a U b) x y + chain (Depth.segment b M c) x y := by
  have dis := (nodup_append'.mp nd).2.2
  have step (i j : V) :
      (if Step (Depth.segment a (U ++ b :: M) c) i j then (1 : ℤ) else 0) =
      (if Step (Depth.segment a U b) i j then 1 else 0) +
      (if Step (Depth.segment b M c) i j then 1 else 0) := by
    rw [split_segment]
    by_cases l : Step (Depth.segment a U b) i j
    · have no : ¬Step (Depth.segment b M c) i j := fun h =>
        dis (step_front l) (step_front h)
      simp [l,no]
    simp [l]
  unfold chain
  rw [step,step]
  ring

lemma chain_flip :
    chain (Depth.segment b P.reverse a) x y = -chain (Depth.segment a P b) x y := by
  rw [← Depth.Strip.reverse,chain_rev]

lemma loop_four (nd : (four a U b M c O d N).Nodup) :
    loop (four a U b M c O d N) x y =
    chain (Depth.segment a U b) x y + chain (Depth.segment b M c) x y +
    (chain (Depth.segment c O d) x y + chain (Depth.segment d N a) x y) := by
  have e : four a U b M c O d N = two a (U ++ b :: M) c (O ++ d :: N) := by
    simp [four,two]
  rw [e] at nd ⊢
  obtain ⟨l,r,_⟩ := nodup_append'.mp (show
    (((a :: U) ++ b :: M) ++ ((c :: O) ++ d :: N)).Nodup by simpa [two] using nd)
  rw [loop_two nd,chain_split l,chain_split r]

lemma loop_band (top : L ~r two a U b W) (bottom : O ~r two c A d B)
    (s : L.Nodup) (t : O.Nodup)
    (l : (four a U b Q d A.reverse c P.reverse).Nodup)
    (r : (four b W a P c B.reverse d Q.reverse).Nodup) :
    loop L = (loop (four a U b Q d A.reverse c P.reverse) +
      loop (four b W a P c B.reverse d Q.reverse)) + loop O := by
  rw [loop_rotate top,loop_rotate bottom]
  funext i j
  simp only [Pi.add_apply,loop_two (top.nodup_iff.mp s),loop_two (bottom.nodup_iff.mp t),
    loop_four l,loop_four r,chain_flip]
  ring

#print axioms chain_split
#print axioms chain_flip
#print axioms loop_four
#print axioms loop_band

end GNRS.Round
