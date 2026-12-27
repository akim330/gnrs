import Proofs.Combinatorics.GNRSChannelAnnulusRotate

/-!
# An oriented wheel interval with all intermediate columns

The two endpoints need not be the first or last vertices in
their blocks. The pieces retained from their own blocks may
therefore be much shorter than the full blocks.
-/

namespace GNRS.Flat.Wheel
open SimpleGraph Set Disc List Strip

variable {V : Type*} {G : SimpleGraph V} {n l r u v k : ℕ}
  {x y : Fin n} {p q : V} (W : Wheel G n) (o : Fin n)

theorem run_inside (lu : l ≤ u) (uv : u ≤ v) (vr : v ≤ r) :
    W.run o u v <:+: W.run o l r := by
  unfold run
  exact ⟨_,_,by rw [arc_add _ lu uv,arc_add _ (lu.trans uv) vr]⟩

/-- The exact ordering of the k consecutive blocks starting at l. -/
theorem run_list (l k : ℕ) :
    (finRange k).flatMap (fun i => W.block (spin o (l+i.val))) = W.run o l (l+k) := by
  have e : (finRange k).map (fun i => l+i.val) = indices l (l+k) := by
    apply List.ext_getElem
    · simp [indices]
    intro i left right
    simp [indices]
  rw [run,arc,← e,List.flatMap_map]

theorem run_mem (rn : r ≤ n) {z : V} (m : z ∈ W.run o l r) :
    ∃ j, l ≤ offset o j ∧ offset o j < r ∧ z ∈ W.block j := by
  obtain ⟨j,lj,jr,b⟩ := arc_mem.mp m
  have e : offset o (spin o j) = j :=
    spin_inj o (offset_lt _ _) (by omega) (spin_offset _ _)
  exact ⟨_,e.symm ▸ lj,e.symm ▸ jr,b⟩

/-- Start at p and finish at q in the chosen orientation. -/
theorem across_blocks (lt : offset o x < offset o y) (hp : p ∈ W.block x)
    (hq : q ∈ W.block y) :
    ∃ Q, Line G p q Q ∧ Q <:+: W.run o (offset o x) (offset o y + 1) ∧
      W.run o (offset o x + 1) (offset o y) <:+: Q := by
  let f := fun i => W.block (spin o i)
  let M := W.run o (offset o x + 1) (offset o y)
  obtain ⟨A,B,e⟩ := List.append_of_mem hp
  obtain ⟨C,D,g⟩ := List.append_of_mem hq
  let Q := p :: (B ++ M ++ C ++ [q])
  have h : Q <:+: W.run o (offset o x) (offset o y + 1) := by
    refine ⟨A,D,?_⟩
    have u := arc_add f (i := offset o x+1) (l := offset o x) (by omega) lt
    have v := arc_add f (l := offset o x) lt.le (Nat.le_succ (offset o y))
    rw [arc_single] at u
    rw [arc_single,← u] at v
    change A ++ Q ++ D = arc f (offset o x) (offset o y+1)
    rw [← v]
    simp [Q,M,run,f,spin_offset,e,g]
  have chain := W.run_chain o (l := offset o x) (by omega) (offset_lt o y)
  have nd := W.run_neat o (l := offset o x) (by omega) (offset_lt o y)
  exact ⟨Q,⟨⟨_,rfl⟩,⟨p :: (B ++ M ++ C),rfl⟩,chain.infix h,nd.sublist h.sublist⟩,h,
    p :: B,C ++ [q],by simp [Q,M]⟩

#print axioms run_inside
#print axioms run_list
#print axioms run_mem
#print axioms across_blocks

end GNRS.Flat.Wheel
