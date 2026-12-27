import Proofs.Combinatorics.GNRSRoundRadial

/-!
# Two actual sectors of the annulus

Their signed boundaries add to the oriented annular boundary.
Use any third path avoiding one sector boundary to synchronize
the two old orientations.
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

namespace Cuts
variable (r : C.Cuts H a b c d U W X Y P Q)
include r

lemma cycle : Circuit G (four a U b Q d X.reverse c P.reverse) := by
  refine ⟨r.nd,by simp [four]; omega,?_⟩
  intro x y n
  rcases (four_steps r.nd).mp n with (u|u)|(u|u)
  · exact C.circuit.edge (((next_arcs r.outer_nd).mpr (.inl u)).rotate r.outer.symm)
  · have s : Step (Depth.segment c X d) y x := by
      rw [← Depth.Strip.reverse] at u
      simpa using u.reverse
    exact (H.circuit.edge (((next_arcs r.inner_nd).mpr (.inl s)).rotate r.inner.symm)).symm
  · exact u.rel r.right.line.chain
  rw [← Depth.Strip.reverse] at u
  exact u.rel r.left.line.reverse.chain

omit r [Fintype V] in
lemma nodes_quad :
    nodes (four a U b Q d X.reverse c P.reverse) =
    (nodes (Depth.segment a U b) ∪ nodes (Depth.segment c X d)) ∪ (nodes P ∪ nodes Q) := by
  rw [quad,nodes_append,nodes_append,nodes_append,nodes_reverse,nodes_reverse]
  exact Set.ext fun _ => by simp only [Set.mem_union]; tauto

lemma subset : nodes (four a U b Q d X.reverse c P.reverse) ⊆ S := by
  rw [nodes_quad]
  exact Set.union_subset (Set.union_subset (r.upper.trans C.inside) (r.lower.trans H.inside))
    (Set.union_subset (fun _ m => (r.left.inside m).1.1) (fun _ m => (r.right.inside m).1.1))

omit r in
def sheet (r : C.Cuts H a b c d U W X Y P Q) :
    Sheet D S (four a U b Q d X.reverse c P.reverse) :=
  ⟨C.conn,r.cycle,r.subset,r.cycle.labeling D,C.sign,C.unit⟩

lemma loop_eq :
    loop L = (loop (four a U b Q d X.reverse c P.reverse) +
      loop (four b W a P c Y.reverse d Q.reverse)) + loop O :=
  loop_band r.outer r.inner C.circuit.nd H.circuit.nd r.nd r.flip.nd

lemma seam_step (s : Step (Depth.segment a P c) a y) :
    C.count a y = r.sheet.count a y + r.flip.sheet.count a y + H.count a y := by
  have off : a ∉ H.face := Set.disjoint_left.mp r.front r.top
  have h : H.count a y = 0 :=
    (H.dichotomy (C.inside r.top) (s.rel r.left.line.chain)).resolve_right fun m =>
      off (H.interior (C.inside r.top) (H.of_count (C.inside r.top) (s.rel r.left.line.chain) m))
  have y_in : y ∈ C.face ∧ y ∉ L := by
    have m := s.right
    simp [Depth.segment] at m
    rcases m with t|t|t
    · exact ((s.rel r.left.line.chain).ne t.symm).elim
    · exact ⟨(r.left.inside t).1,fun u => (r.left.inside t).2 (.inl u)⟩
    subst y
    exact ⟨r.back r.bottom,fun u => Set.disjoint_left.mp r.sep u r.bottom⟩
  have back : Next (four a U b Q d X.reverse c P.reverse) y a :=
    (four_steps r.nd).mpr (.inr (.inr (by rw [← Depth.Strip.reverse]; exact s.reverse)))
  have f : Next (four b W a P c Y.reverse d Q.reverse) a y :=
    (four_steps r.flip.nd).mpr (.inr (.inl s))
  rw [(C.step_off y_in.1 y_in.2 (s.rel r.left.line.chain).symm).2,r.sheet.backward back,
    r.flip.sheet.forward f,h]
  norm_num

theorem split (pass : Via G (S \ nodes (four a U b Q d X.reverse c P.reverse)) u x)
    (outsideC : u ∉ C.face) (outsideH : u ∉ H.face)
    (insideC : x ∈ C.face \ nodes L) (insideH : x ∈ H.face \ nodes O) :
    C.Split H r.sheet r.flip.sheet := by
  have same := C.direction H r.sheet r.flip.sheet r.loop_eq pass outsideC outsideH insideC insideH
  have ne : a ≠ c := fun e => Set.disjoint_left.mp r.sep r.top (e.symm ▸ r.bottom)
  obtain ⟨y,s⟩ := Step.out r.left.line.start r.left.line.last ne
  exact fun _ _ m _ _ => C.annular_sum H r.sheet r.flip.sheet r.loop_eq
    rfl rfl same (C.inside r.top) (r.seam_step s) m _

#print axioms cycle
#print axioms nodes_quad
#print axioms subset
#print axioms sheet
#print axioms loop_eq
#print axioms seam_step
#print axioms split

end Cuts
end Sheet
end GNRS.Round
