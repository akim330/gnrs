import Proofs.Combinatorics.GNRSChannelAnnulusCuts
import Proofs.Combinatorics.GNRSChannelRingArc

/-!
# Merging the blocks of a wheel around selected columns

If only some of the columns of a channel are kept, every wheel is still
needed as a whole circuit. We cut the circuit into as many consecutive
runs of old blocks as there are selected columns. Each run contains the
old block of its own column, so all contacts of the kept radial paths
remain in the block with the correct index.
-/

noncomputable section
open scoped Classical
namespace GNRS.Flat
open SimpleGraph Disc Set List Strip

variable {V : Type*} {G : SimpleGraph V} {n m : ℕ} {o : Fin n} {f : Fin m → Fin n}

/-- The last position is followed by the first one, for every cut. -/
theorem spin_wrap (o : Fin n) : Boundary.Next (spin o (n-1)) (spin o 0) := by
  have pos : 0 < n := Nat.zero_lt_of_lt o.isLt
  have a : (spin o 0).val = o.val := by
    change (0+o.val)%n = _
    rw [Nat.zero_add,Nat.mod_eq_of_lt o.isLt]
  have b : (spin o (n-1)).val = (n-1+o.val)%n := rfl
  by_cases h : o.val = 0
  · rw [h,Nat.add_zero,Nat.mod_eq_of_lt (by omega)] at b
    exact .inr ⟨by omega,by omega⟩
  rw [show n-1+o.val = o.val-1+n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)] at b
  exact .inl (by omega)

namespace Wheel
variable (W : Wheel G n) (Q : Parts o m 0 n)

/-- The run of old blocks assigned to the selected column i. -/
def merge (hm : 4 ≤ m) : Wheel G m where
  count := hm
  block i := W.run o (Q.cut i) (Q.cut (i+1))
  start i := W.start (spin o (Q.cut i))
  stop i := W.stop (spin o (Q.cut (i+1)-1))
  line i := by
    obtain ⟨_,b,c⟩ := Q.bounds i.isLt
    refine ⟨?_,?_,W.run_chain o b.le c,W.run_neat o b.le c⟩
    · obtain ⟨T,e⟩ := (W.line (spin o (Q.cut i))).first
      refine ⟨T ++ W.run o (Q.cut i+1) (Q.cut (i+1)),?_⟩
      rw [run,← arc_add _ (Nat.le_succ (Q.cut i)) b,arc_single,e]
      rfl
    obtain ⟨T,e⟩ := (W.line (spin o (Q.cut (i+1)-1))).last
    refine ⟨W.run o (Q.cut i) (Q.cut (i+1)-1) ++ T,?_⟩
    have s := arc_single (fun j => W.block (spin o j)) (Q.cut (i+1)-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ Q.cut (i+1))] at s
    rw [run,← arc_add _ (show Q.cut i ≤ Q.cut (i+1)-1 by omega) (Nat.sub_le _ _),s,e,
      List.append_assoc]
    rfl
  join i j step := by
    apply W.join
    obtain ⟨_,b,c⟩ := Q.bounds i.isLt
    rcases step with h|⟨h,z⟩
    · have s := spin_step o (i := Q.cut (i+1)-1) (by
        obtain ⟨_,u,v⟩ := Q.bounds j.isLt
        rw [← h] at u v
        omega)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ Q.cut (i+1))] at s
      rwa [← h]
    rw [h,z,Q.start,Q.stop]
    exact spin_wrap o
  apart i j ne := by
    -- The offsets of the old columns determine the run.
    apply Set.disjoint_left.mpr
    intro x hx hy
    obtain ⟨_,_,c⟩ := Q.bounds i.isLt
    obtain ⟨_,_,c'⟩ := Q.bounds j.isLt
    obtain ⟨u,a,b,h⟩ := W.run_mem o c hx
    obtain ⟨v,a',b',h'⟩ := W.run_mem o c' hy
    have uv : u = v := by
      by_contra no
      exact Set.disjoint_left.mp (W.apart u v no) h h'
    subst v
    rcases Nat.lt_or_gt_of_ne (Fin.val_injective.ne ne) with lt|lt
    · have := Q.mono (show i.val+1 ≤ j.val from lt) j.isLt.le
      omega
    have := Q.mono (show j.val+1 ≤ i.val from lt) i.isLt.le
    omega

variable (hm : 4 ≤ m)

/-- Merging only changes the starting point of the circuit. -/
theorem merge_rim : W.rim ~r (W.merge Q hm).rim := by
  have e : (W.merge Q hm).rim = W.run o 0 n := by
    rw [← Q.whole W]
    change (finRange m).flatMap (fun i : Fin m => W.run o (Q.cut i) (Q.cut (i+1))) = _
    have r : (finRange m).map Fin.val = indices 0 m := by
      apply List.ext_getElem <;> simp [indices]
    rw [arc,← r,List.flatMap_map]
  rw [e]
  exact W.rotation o

theorem merge_nodes : nodes (W.merge Q hm).rim = nodes W.rim :=
  Set.ext fun _ => (W.merge_rim Q hm).mem_iff.symm

/-- The block of a selected column is contained in its run. -/
theorem merge_block (pick : ∀ i : Fin m, spin o (Q.pick i) = f i) (i : Fin m) :
    nodes (W.block (f i)) ⊆ nodes ((W.merge Q hm).block i) := by
  obtain ⟨a,b⟩ := Q.inside i.isLt
  rw [← pick i]
  exact W.contains o a b

end Wheel

/-- Every selection in cyclic order gives such a partition. -/
theorem Parts.around (hm : 0 < m) (f : Fin m → Fin n) (inc : StrictMono (Bend.clock o ∘ f)) :
    ∃ Q : Parts o m 0 n, ∀ i : Fin m, spin o (Q.pick i) = f i :=
  Parts.select hm f inc le_rfl fun i => ⟨Nat.zero_le _,offset_lt o (f i)⟩

#print axioms spin_wrap
#print axioms Wheel.merge
#print axioms Wheel.merge_rim
#print axioms Wheel.merge_nodes
#print axioms Wheel.merge_block
#print axioms Parts.around
end GNRS.Flat
