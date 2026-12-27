import Proofs.Combinatorics.GNRSStripDomain

/-!
# Reserve the two outermost marked columns for the turns

The no-cross test takes place inside the local domain, hence uses
only marks of the first buffer. To turn a crossing around a spare bar
one may need a whole extra column at either end. Include every mark
of the second buffer lying in the society in the allowed support.
-/

noncomputable section
namespace GNRS.Strip
open SimpleGraph Flat Set

variable {V ι : Type*} {G : SimpleGraph V} {T S Z : Set V}
    {i j : ι} {F : Layers T ι 2}

def available (G : SimpleGraph V) (S Z : Set V) (F : Layers T ι 2) (i : ι) :=
  domain G S Z F i ∪ (S ∩ F.zone 2 i)

lemma available_sub (G : SimpleGraph V) (S Z : Set V) (F : Layers T ι 2) (i : ι) :
    available G S Z F i ⊆ S :=
  union_subset ((domain_sub _ _ _ _ _).trans sdiff_subset) inter_subset_left

lemma available_mark {x : V} (mem : x ∈ available G S Z F i) (m : x ∈ T) : x ∈ F.zone 2 i :=
  mem.elim (fun a => F.mono (by decide : 1 ≤ 2) le_rfl i (domain_mark a m)) And.right

lemma available_disjoint (h : F.Clean G Z i) (ne : i ≠ j) :
    Disjoint (available G S Z F i) (available G S Z F j) := by
  apply Set.disjoint_left.mpr
  intro x u v
  have bad : x ∉ T := fun m =>
    Set.disjoint_left.mp (F.apart i j ne) (available_mark u m) (available_mark v m)
  exact Set.disjoint_left.mp (domain_disjoint h ne (S := S))
    (u.resolve_right (fun a => bad (F.marked i a.2)))
    (v.resolve_right (fun a => bad (F.marked j a.2)))

#print axioms available
#print axioms available_sub
#print axioms available_mark
#print axioms available_disjoint
end GNRS.Strip
