import Proofs.Combinatorics.GNRSStripVertical

/-!
# Six crossed layers at one bank

Use the first six interior columns for the vertical paths and
the last six levels below the active rim for the horizontal arcs.
The two banks use disjoint halves of the common gate index.
-/

noncomputable section
namespace GNRS.Strip
open SimpleGraph Disc Flat Set List

variable {V : Type*} {G : SimpleGraph V} {S K R Z I : Set V}
    {p₀ w h k n d a c q : ℕ} {U : Channel G n d} {s : Survey U S K a c}
    {M : Belt G S p₀ w h k} {m : Marks M R} {e rev : Bool}
    {o : Fin n} {f : Fin w → Fin n} {i : Fin q} {B : List V} {W : Blocks w q}

namespace Blocks


def selected (wide : 6 ≤ W.count i) (j : Fin 6) : Fin w :=
  ⟨W.base i+1+j.val,(W.six _ _ wide).trans (W.space _)⟩

def entry (wide : 6 ≤ W.count i) (e : Bool) (j : Fin 6) : Fin (2*W.count i) :=
  if e then ⟨j.val,by omega⟩ else ⟨2*W.count i-1-j.val,by omega⟩

variable (wide : 6 ≤ W.count i)

lemma above (j : Fin 6) : W.near i < selected wide j := by
  simp only [near,selected,Fin.mk_lt_mk]
  omega

lemma below (j : Fin 6) : selected wide j < W.far i := W.six i j wide

lemma selected_inj : Function.Injective (selected wide) := by
  intro j l eq
  have := congrArg Fin.val eq
  simp only [selected] at this
  omega

lemma entry_inj (e : Bool) : Function.Injective (entry wide e) := by
  intro j l eq
  have := congrArg Fin.val eq
  unfold entry at this
  split at this <;> dsimp only at this <;> omega

lemma halves (j l : Fin 6) : entry wide true j ≠ entry wide false l := by
  intro eq
  have := congrArg Fin.val eq
  simp only [entry,ite_true,Bool.false_eq_true,ite_false] at this
  omega

lemma selected_pin (m : Marks M R) (e : Bool) (j : Fin 6) :
    m.gates W i (entry wide e j) = m.pin e (selected wide j).val := by
  unfold Marks.gates Marks.gate
  dsimp only [selected]
  cases e
  · have h : W.count i ≤ (entry wide false j).val := by
      simp only [entry,Bool.false_eq_true,ite_false]
      omega
    rw [ite_eq_right h.not_gt,slot_bottom _ h]
    congr 1
    simp only [entry,Bool.false_eq_true,ite_false]
    omega
  have h : (entry wide true j).val < W.count i := by simp only [entry,ite_true]; omega
  rw [ite_eq_left h,slot_top _ h]
  rfl

end Blocks

namespace Approach
open Blocks
variable (p : Approach s m e o f rev B)
include p

theorem six (quiet : M.Quiet W Z i) (first : 0 < W.base i) (wide : 6 ≤ W.count i)
    (clean : Disjoint (heldPart U a c o f W i) Z) (deep : Deep s (M.area W i Z) I) :
    ∃ b : Rungs (Steiner.internal G (M.area W i Z)) I (M.area W i Z \ R) (m.gates W i),
      b.pin = entry wide e ∧
      ∀ j, Barrier (Steiner.internal G (M.area W i Z)) I (m.face W i e) (b.row j) := by
  let t := fun j : Fin 6 => c-6+j.val
  have := s.space
  have lo (j) : a < t j := by unfold t; omega
  have hi (j) : t j < c := by unfold t; omega
  choose row other r using fun j => s.shelf (lo j) (hi j) o (p.unique.ne (W.near_lt i).ne)
  choose next u v using fun j => p.inward quiet (above wide j) (below wide j)
  have h j := p.horizontal (lo j) (hi j) (r j) clean
  refine ⟨⟨row,fun j => nodes (U.track (c-6) c (f (selected wide j))),
    entry wide e,next,?_,?_,u,?_,entry_inj wide _,fun j => (h j).2,?_,?_,?_,?_⟩,rfl,?_⟩
  · intro j x m
    exact ⟨(h j).1 m,Set.disjoint_left.mp deep.off
      (.inl ⟨t j,by unfold t; omega,by unfold t; omega,(r j).on_rim m⟩)⟩
  · exact fun j => p.spoke quiet (above wide j) (below wide j) deep
  · intro j
    rw [selected_pin]
    exact v j
  · exact fun j => p.track_conn quiet (above wide j) (below wide j)
  · intro j l ne
    exact (U.apart (t j) ((hi j).le.trans s.size) (t l) ((hi l).le.trans s.size)
      (by unfold t; omega)).mono (r j).on_rim (r l).on_rim
  · intro j l ne
    exact (U.columns s.size (p.unique.ne ((selected_inj wide).ne ne))).mono
      (U.track_sub (by omega) s.size _) (U.track_sub (by omega) s.size _)
  · intro j l
    exact p.meet_spoke (above wide l) (below wide l) (by unfold t; omega) (hi j) (r j)
  intro j
  exact p.barrier quiet first (lo j) (hi j) (r j) (deep.away _ (by unfold t; omega) (hi j))

#print axioms six
end Approach
#print axioms Blocks.selected
#print axioms Blocks.entry
#print axioms Blocks.above
#print axioms Blocks.below
#print axioms Blocks.selected_inj
#print axioms Blocks.entry_inj
#print axioms Blocks.halves
#print axioms Blocks.selected_pin
end GNRS.Strip
