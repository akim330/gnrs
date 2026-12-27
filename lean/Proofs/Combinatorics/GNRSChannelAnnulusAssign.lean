import Proofs.Combinatorics.GNRSChannelAnnulusReady
import Mathlib.Data.Fin.Rev

/-!
# Both orientations of an ordered bank

The pin and the original wheel block carrying it are prescribed,
even when the whole bank is read backwards. The output retains
each such block as an infix in the corresponding orientation.
-/

namespace GNRS.Flat.Channel
open SimpleGraph Disc Set Strip List

variable {V : Type*} {G : SimpleGraph V} {S : Set V} {n d w k l r a : ℕ}
  {C : Channel G n d} {o : Fin n} {f : Fin w → Fin n} {rev : Bool}
  {pin : ℕ → V} {block : ℕ → List V}

/-- Reverse the whole list if requested, including its blocks. -/
def read (rev : Bool) (L : List V) := if rev then L.reverse else L

/-- Every selected column has its actual pin and entire wheel block
inside the indicated bank position. -/
structure Assigned (C : Channel G n d) (a : ℕ) (f : Fin w → Fin n) (rev : Bool)
    (pin : ℕ → V) (block : ℕ → List V) : Prop where
  eq : ∀ i : Fin w, pin i.val = C.stop (a-1) (f i)
  full : ∀ i : Fin w, read rev ((C.wheel a).block (f i)) <:+: block i.val

theorem Assigned.sub (h : C.Assigned a f rev pin block) (i : Fin w) :
    nodes ((C.wheel a).block (f i)) ⊆ nodes (block i.val) := by
  intro z hz
  apply (h.full i).sublist.subset
  cases rev
  · exact hz
  exact List.mem_reverse.mpr hz

theorem nodes_read (rev : Bool) (L : List V) : nodes (read rev L) = nodes L := by
  cases rev
  · rfl
  exact nodes_reverse

/-- The selected bank is in the indicated order in the old wheel.
A common cut is used for the two banks when both lie on one wheel. -/
def Sorted (o : Fin n) (f : Fin w → Fin n) (rev : Bool) : Prop :=
  if rev then StrictAnti (Bend.clock o ∘ f) else StrictMono (Bend.clock o ∘ f)

theorem Ready.assign (h : C.Ready S a k) (hw : 0 < w) (sorted : Sorted o f rev)
    (rn : r ≤ n) (within : ∀ i, l ≤ offset o (f i) ∧ offset o (f i) < r) :
    ∃ (Q : Parts o w l r) (A : Wing G S w k), A.footprint ⊆ (Q.wing h).footprint ∧
      C.Assigned a f rev A.pin A.block ∧ read rev A.rim = (C.wheel a).run o l r := by
  cases rev
  · obtain ⟨Q,eq⟩ := Parts.select hw f sorted rn within
    refine ⟨Q,Q.wing h,Subset.rfl,⟨?_,?_⟩,Q.rim h⟩
    · intro i
      rw [← eq i]
      rfl
    intro i
    rw [← eq i]
    exact Q.contains_block h i.isLt
  have inc : StrictMono (Bend.clock o ∘ (f ∘ Fin.rev)) :=
    fun _ _ lt => (show StrictAnti (Bend.clock o ∘ f) from sorted) (Fin.rev_lt_rev.mpr lt)
  obtain ⟨Q,eq⟩ := Parts.select hw (f ∘ Fin.rev) inc rn (fun i => within i.rev)
  have pos (i : Fin w) : Q.col (w-1-i.val) = f i := by
    have e := eq i.rev
    simp only [Function.comp_apply,Fin.rev_rev,Fin.val_rev] at e
    rw [show w-1-i.val = w-(i.val+1) by omega]
    exact e
  refine ⟨Q,(Q.wing h).flip,(Q.wing h).flip_sub,⟨?_,?_⟩,?_⟩
  · intro i
    exact congrArg (C.stop (a-1)) (pos i)
  · intro i
    rw [← pos i]
    exact List.reverse_infix.mpr (Q.contains_block h (show w-1-i.val < w by omega))
  change (Q.wing h).flip.rim.reverse = _
  rw [Wing.flip_rim,List.reverse_reverse,Q.rim]

#print axioms Assigned.sub
#print axioms Ready.assign

end GNRS.Flat.Channel
