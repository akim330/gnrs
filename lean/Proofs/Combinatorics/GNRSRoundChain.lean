import Proofs.Combinatorics.GNRSRoundLinear
import Proofs.Combinatorics.GNRSDepthStrands

/-!
# Cancellation along a shared path

Compute the signed circulation by adding the contributions of
individual open paths. Reversing the cutting path on the second
piece cancels every term of that path.
-/

noncomputable section
open scoped Classical
namespace GNRS.Round
open SimpleGraph Disc Depth Depth.Strip List

variable {V : Type*} {G : SimpleGraph V}
  {x y z a b c d : V} {L M N O P Q U W : List V}

/-- Either orientation of a path contributes with its sign. -/
def chain (P : List V) (x y : V) : ℤ :=
  (if Step P x y then 1 else 0) - (if Step P y x then 1 else 0)

lemma chain_rev : chain P.reverse x y = -chain P x y := by
  have h (a b : V) : Step P.reverse a b ↔ Step P b a :=
    ⟨fun s => by simpa using s.reverse,fun s => s.reverse⟩
  simp only [chain,h]
  ring

lemma step_head (s : Step (P ++ [a]) x y) : x ∈ P := by
  let R : V → V → Prop := fun u _ => u ∈ P
  have p : P.IsChain R := by
    rw [List.isChain_iff_forall_rel_of_append_cons_cons]
    intro u v l r eq
    exact show u ∈ P by rw [eq]; simp
  exact s.rel (p.append (List.isChain_singleton _) (fun _ m _ _ => List.mem_of_mem_getLast? m))

lemma step_front (s : Step (segment a U b) x y) : x ∈ a :: U :=
  step_head (a := b) s

lemma loop_two (nd : (two a U b W).Nodup) :
    loop (two a U b W) x y =
      chain (segment a U b) x y + chain (segment b W a) x y := by
  have sp := (List.nodup_append.mp
    (show ((a :: U) ++ b :: W).Nodup from nd)).2.2
  have value (i j : V) : (if Next (two a U b W) i j then (1 : ℤ) else 0) =
      (if Step (segment a U b) i j then 1 else 0) +
      (if Step (segment b W a) i j then 1 else 0) := by
    have e : Next (two a U b W) i j ↔
        Step (segment a U b) i j ∨ Step (segment b W a) i j := next_arcs nd
    rw [e]
    by_cases l : Step (segment a U b) i j
    · have r : ¬Step (segment b W a) i j := fun s => sp _ (step_front l) _ (step_front s) rfl
      simp [l,r]
    simp [l]
  unfold loop chain
  rw [value,value]
  ring

lemma loop_rotate (r : L ~r O) : loop L = loop O := by
  funext i j
  have ord (a b : V) : Next L a b ↔ Next O a b :=
    ⟨fun s => s.rotate r,fun s => s.rotate r.symm⟩
  simp only [loop,ord]

lemma loop_split (r : L ~r two a U b W) (nd : L.Nodup)
    (l : (two a P b W).Nodup) (q : (two b P.reverse a U).Nodup) :
    loop L = loop (two a P b W) + loop (two b P.reverse a U) := by
  rw [loop_rotate r]
  funext i j
  rw [Pi.add_apply,Pi.add_apply,loop_two (r.nodup_iff.mp nd),loop_two l,loop_two q,
    ← Depth.Strip.reverse,chain_rev]
  ring

lemma Circuit.on_arcs (nd : (two a U b W).Nodup)
    (long : 3 ≤ (two a U b W).length)
    (first : ∀ ⦃x y⦄, Step (segment a U b) x y → G.Adj x y)
    (last : ∀ ⦃x y⦄, Step (segment b W a) x y → G.Adj x y) :
    Circuit G (two a U b W) :=
  ⟨nd,long,fun _ _ n => ((next_arcs nd).mp n).elim (fun u => first u) (fun u => last u)⟩

#print axioms chain
#print axioms chain_rev
#print axioms step_head
#print axioms step_front
#print axioms loop_two
#print axioms loop_rotate
#print axioms loop_split
#print axioms Circuit.on_arcs

end GNRS.Round
