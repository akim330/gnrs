import Proofs.Combinatorics.GNRSBendNested

/-!
# A crooked transaction contains a cross

Take a chord whose ends are as close together as possible in the
linear order. Since it is not peripheral, there is a mark between its
ends. The partner of that mark is not between them, by the choice of
the chord. So these two chords cross.
-/

namespace GNRS.Bend

variable {n : ℕ} {M : Family n}

/-- Four marks in increasing order whose alternate members are joined
form one nested cross, read from the first index. -/
theorem nested_one {a b c d : Fin n} (ac : ({a,c} : Chord n) ∈ M) (bd : ({b,d} : Chord n) ∈ M)
    (ab : a < b) (bc : b < c) (cd : c < d) : Nested M 1 := by
  have pos : 0 < n := by have := a.isLt; omega
  let o : Fin n := ⟨0,pos⟩
  -- From the first index the clock is the usual order.
  have val (x : Fin n) : clock o x = x.val := by
    rw [clock,ite_eq_left (Fin.le_def.mpr (Nat.zero_le _))]
  refine ⟨o,⟨fun _ => a,fun _ => b,fun _ => c,fun _ => d,fun _ => ac,fun _ => bd,
    fun _ => ?_,fun _ => ?_,fun i j ij => ?_,fun _ _ => ?_⟩,fun i j ij => ?_⟩
  · rw [val,val]; exact ab
  · rw [val,val]; exact cd
  · exact absurd ij (by omega)
  · rw [val,val]; exact bc
  exact absurd ij (by omega)

/-- Every nonempty matching without peripheral chords has a cross. -/
theorem Matching.cross (m : Matching M) (np : NoPeripheral M) (ne : M.Nonempty) :
    Nested M 1 := by
  classical
  -- The possible distances between the two ends of a chord.
  let P (l : ℕ) := ∃ a b : Fin n, a < b ∧ ({a,b} : Chord n) ∈ M ∧ b.val - a.val = l
  have some : ∃ l, P l := by
    obtain ⟨p,hp⟩ := ne
    obtain ⟨x,y,xy,rfl⟩ := Finset.card_eq_two.mp (m.two _ hp)
    rcases lt_or_gt_of_ne xy with lt | gt
    · exact ⟨_,x,y,lt,hp,rfl⟩
    exact ⟨_,y,x,gt,Finset.pair_comm x y ▸ hp,rfl⟩
  obtain ⟨a,b,ab,hp,eq⟩ := Nat.find_spec some
  obtain ⟨x,⟨q,hq,hx⟩,mid⟩ := np _ hp a (by simp) b (by simp) ab.ne
  have ax : a < x ∧ x < b := by unfold Between at mid; omega
  obtain ⟨y,hy,xy⟩ := m.other hq hx
  have pair := m.pair hq hx hy xy
  subst pair
  -- The partner of x is not an end of the shortest chord.
  have off (z : Fin n) (hz : z ∈ ({a,b} : Chord n)) : y ≠ z := by
    rintro rfl
    have e := m.unique hp hq hz hy
    have : x ∈ ({a,b} : Chord n) := e ▸ hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at this
    omega
  have ya := off a (by simp)
  have yb := off b (by simp)
  rcases lt_or_gt_of_ne ya with lt | gt
  · exact nested_one (Finset.pair_comm x y ▸ hq) hp lt ax.1 ax.2
  rcases lt_or_gt_of_ne yb with lt | above
  · -- Otherwise the chord xy would be shorter.
    exfalso
    rcases lt_or_gt_of_ne xy with u | u
    · exact Nat.find_min some (m := y.val-x.val) (by omega) ⟨x,y,u,hq,rfl⟩
    exact Nat.find_min some (m := x.val-y.val) (by omega)
      ⟨y,x,u,Finset.pair_comm x y ▸ hq,rfl⟩
  exact nested_one hp hq ax.1 ax.2 above

theorem Crooked.cross (h : Crooked M) (ne : M.Nonempty) : Nested M 1 :=
  h.toMatching.cross h.nonperipheral ne

#print axioms nested_one
#print axioms Matching.cross
#print axioms Crooked.cross

end GNRS.Bend
