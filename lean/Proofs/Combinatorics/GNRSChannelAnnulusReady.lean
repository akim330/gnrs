import Proofs.Combinatorics.GNRSChannelAnnulusTile
import Proofs.Combinatorics.GNRSChannelAnnulusWing

/-!
# Obtaining a wing from the reserved channel rows

At row a the whole wheel belongs to the society. Beyond that wheel
only the chosen incoming paths and the deeper wheels are used, all
outside the society. The selected pins are precisely the ends of the
paths arriving from row a−1.
-/

namespace GNRS.Flat
open SimpleGraph Disc Set Strip List

variable {V : Type*} {G : SimpleGraph V} {S : Set V} {n d w k l r a : ℕ}
  {C : Channel G n d} {o : Fin n}

/-- The designated levels are available to build one or both sides
of a transaction belt. -/
structure Channel.Ready (C : Channel G n d) (S : Set V) (a k : ℕ) : Prop where
  pos : 1 ≤ a
  room : a+k ≤ d
  inside : nodes (C.wheel a).rim ⊆ S
  outside : C.band a k ∩ S ⊆ nodes (C.wheel a).rim

namespace Parts

variable (Q : Parts o w l r) (h : C.Ready S a k)

/-- Contract each run on each level and keep the designated inward
contact as the pin of its level-zero block. -/
def wing (Q : Parts o w l r) (h : C.Ready S a k) : Wing G S w k where
  cell := Q.tile C a
  conn _ _ hi ht := Q.tile_conn C hi (by have := h.room; omega)
  dis _ _ _ _ hi ht hj hu ne :=
    Q.tile_dis C hi hj (by have := h.room; omega) (by have := h.room; omega) ne
  hor _ t hi _ := Q.tile_across C a t hi
  ver i _ _ ht := Q.tile_down C i (by have := h.room; omega)
  cover _ _ hi ht := Q.tile_cover C hi (by have := h.room; omega)
  block i := Q.slab C a i 0
  pin i := C.stop (a-1) (Q.col i)
  point i hi := by
    have mem := C.root h.pos (by have := h.room; omega) (Q.col i)
    rw [C.begin_row] at mem
    exact Q.take_block C (a := a) (t := 0) hi mem
  nd _ hi := Q.neat C _ _ hi
  chain _ hi := Q.chain C _ _ hi
  first _ hi := Q.zero C _ hi
  sub i hi := by
    intro z hz
    obtain ⟨j,_,_,place⟩ := Q.tile_locate C hi hz
    rw [C.begin_row] at place
    exact h.inside ((C.wheel a).sub _ place)
  off i t hi ht hk := by
    apply Set.disjoint_left.mpr
    intro z hz mem
    obtain ⟨j,_,_,here⟩ := Q.tile_locate C hi mem
    have initial := h.outside ⟨C.reach hk here,hz⟩
    obtain ⟨u,b⟩ := (C.wheel a).listed.mp initial
    have at0 : z ∈ C.base a u 0 := by rw [C.begin_row]; exact b
    have := h.room
    exact Set.disjoint_left.mp
      (C.base_dis (r := t) (s := 0) (a := a) (by omega) (by omega) (.inr ht.ne')) here at0

theorem rim : (Q.wing h).rim = (C.wheel a).run o l r :=
  Q.whole (C.wheel a)

theorem foot : (Q.wing h).footprint ⊆ C.band a k := by
  rintro z ⟨i,hi,t,ht,cell⟩
  obtain ⟨j,_,_,mem⟩ := Q.tile_locate C hi (show z ∈ Q.tile C a i t from cell)
  exact C.reach (Nat.le_of_lt_succ ht) mem

/-- Disjoint intervals of a single channel define disjoint wings.
There is no need for a gap between the intervals. -/
theorem wings_apart {s} (P : Parts o w r s) :
    Disjoint (Q.wing h).footprint (P.wing h).footprint := by
  apply Set.disjoint_left.mpr
  rintro z ⟨i,hi,t,ht,left⟩ ⟨j,hj,u,hu,right⟩
  have := h.room
  have := Q.overlap C P hi hj (a := a) (t := t) (t' := u) (by omega) (by omega) left right
  have := Q.bounds hi
  have := P.bounds hj
  omega

theorem contains_block {i} (hi : i < w) :
    (C.wheel a).block (Q.col i) <:+: (Q.wing h).block i := by
  have eq := arc_split (fun t => (C.wheel a).block (spin o t))
    (Q.inside hi).1 (Q.inside hi).2
  exact ⟨_,_,eq.symm⟩

#print axioms wing
#print axioms rim
#print axioms wings_apart
#print axioms contains_block

end Parts
end GNRS.Flat
