import Proofs.Combinatorics.GNRSStripAccess

/-!
# The gate order is the order on the active perimeter

The pin sequence is strictly increasing in the list of local
vertices, including arbitrary extra vertices of their blocks.
Its index map therefore reflects the cyclic ternary order.
-/

noncomputable section
namespace GNRS.Strip
open SimpleGraph Disc Ear Set List

variable {V : Type*} {G : SimpleGraph V} {S R : Set V} {p w h k n q l : ℕ}
    {M : Belt G S p w h k} {L : List V} {g : Fin n → V}

/-- Smaller port list in the given full perimeter. -/
structure Ports (L : List V) (g : Fin n → V) where
  pos : Fin n → Fin L.length
  mono : StrictMono pos
  matchPin : ∀ i, L.get (pos i) = g i

lemma Ports.inj (d : Ports L g) (nd : L.Nodup) : Function.Injective g := by
  intro i j e
  apply d.mono.injective
  apply nd.injective_get
  rw [d.matchPin,d.matchPin,e]

lemma Ports.order (d : Ports L g) (i j k : Fin n)
    (t : Bend.Between (d.pos i) (d.pos j) (d.pos k)) : Bend.Between i j k := by
  simpa only [Bend.Between,d.mono.lt_iff_lt] using t

namespace Marks
variable (m : Marks M R)

lemma gate_pair (room : l+n+1 < w) {i j : Fin (2*n)} (ij : i < j) :
    [m.gate l n i,m.gate l n j] <+ m.rim (l+1) (l+n+1) := by
  have b := slot_in l i
  have c := slot_in l j
  unfold gate rim
  split_ifs with u v t
  · have compare : slot l i < slot l j := by
      rw [slot_top _ u,slot_top _ v]
      omega
    exact List.sublist_append_of_sublist_left (arc_pair b.1 compare c.2
      (m.point true (by omega)) (m.point true (by omega)))
  · have left := (arc_mem (f := m.block true)).mpr ⟨slot l i,b.1,b.2,m.point true (by omega)⟩
    have right := (arc_mem (f := m.block false)).mpr ⟨slot l j,c.1,c.2,m.point false (by omega)⟩
    exact (List.singleton_sublist.mpr left).append
      (List.singleton_sublist.mpr (List.mem_reverse.mpr right))
  · omega
  have compare : slot l j < slot l i := by
    rw [slot_bottom _ (by omega),slot_bottom _ (by omega)]
    omega
  exact List.sublist_append_of_sublist_right
    (arc_pair c.1 compare b.2 (m.point false (by omega)) (m.point false (by omega))).reverse

def ports (U : Blocks w q) (i : Fin q) :
    Ports (m.edgeList U i) (m.gates U i) := by
  have room := U.space i
  have choose (j : Fin (2*U.count i)) :=
    List.mem_iff_get.mp (m.gate_mem room j)
  let pos := fun j => Classical.choose (choose j)
  have eq (j) : (m.edgeList U i).get (pos j) = m.gates U i j :=
    Classical.choose_spec (choose j)
  refine ⟨pos,?_,eq⟩
  intro x y xy
  apply (Ear.pair_indices (L := m.edgeList U i) (m.rim_nd _ room.le)).mp
  rw [eq,eq]
  exact m.gate_pair room xy

lemma gate_old (U : Blocks w q) (i : Fin q) (j : Fin (2*U.count i)) :
    m.gates U i j ∈ R :=
  ((m.mem_rim (U.space i).le).mp (m.gate_mem (U.space i) j)).1

end Marks

#print axioms Ports
#print axioms Ports.inj
#print axioms Ports.order
#print axioms Marks.gate_pair
#print axioms Marks.ports
#print axioms Marks.gate_old
end GNRS.Strip
