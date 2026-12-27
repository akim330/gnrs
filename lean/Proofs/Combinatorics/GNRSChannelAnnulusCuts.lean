import Proofs.Combinatorics.GNRSChannelAnnulusRotate

/-!
# Assigning every unused column to a selected column

Partition one interval [l,r) of the wheel after a prescribed cut.
Begin a new block at each selected position after the first. Give
the initial and final unused runs to the first and last blocks.
-/

namespace GNRS.Flat
open SimpleGraph Disc Set Strip List

variable {V : Type*} {G : SimpleGraph V} {n w i j l r : ℕ} {o : Fin n}

/-- Offsets of the cuts and of a distinguished column in every run. -/
structure Parts (o : Fin n) (w l r : ℕ) where
  cut : ℕ → ℕ
  pick : ℕ → ℕ
  start : cut 0 = l
  stop : cut w = r
  inside : ∀ ⦃i⦄, i < w → cut i ≤ pick i ∧ pick i < cut (i+1)
  end_le : r ≤ n

namespace Parts

theorem select (hw : 0 < w) (f : Fin w → Fin n)
    (order : StrictMono (Bend.clock o ∘ f)) (rn : r ≤ n)
    (within : ∀ i, l ≤ offset o (f i) ∧ offset o (f i) < r) :
    ∃ Q : Parts o w l r, ∀ i : Fin w, spin o (Q.pick i.val) = f i := by
  let pick (i) := if h : i < w then offset o (f ⟨i,h⟩) else r
  let cut i := if i = 0 then l else pick i
  have value (i : Fin w) : pick i.val = offset o (f i) := by
    unfold pick
    rw [dite_eq_left i.isLt]
  have sorted (i) (hi : i < w) : cut i ≤ pick i ∧ pick i < cut (i+1) := by
    have eq := value ⟨i,hi⟩
    change pick i = _ at eq
    rw [show cut (i+1) = pick (i+1) by simp [cut]]
    constructor
    · unfold cut
      split
      · rw [eq]
        exact (within _).1
      exact le_rfl
    rw [eq]
    by_cases lt : i+1 < w
    · have v := value ⟨i+1,lt⟩
      change pick (i+1) = _ at v
      rw [v]
      exact offset_mono _ (order (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _)))
    unfold pick
    rw [dite_eq_right lt]
    exact (within _).2
  refine ⟨⟨cut,pick,by simp [cut],by simp [cut,pick,hw.ne'],sorted,rn⟩,?_⟩
  intro i
  change spin o (pick i.val) = f i
  rw [value,spin_offset]

variable (Q : Parts o w l r)

theorem mono (ij : i ≤ j) (jw : j ≤ w) : Q.cut i ≤ Q.cut j := by
  induction j, ij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    obtain ⟨a,b⟩ := Q.inside jw
    exact (ih (by omega)).trans (a.trans b.le)

theorem bounds (hi : i < w) :
    l ≤ Q.cut i ∧ Q.cut i < Q.cut (i+1) ∧ Q.cut (i+1) ≤ r := by
  obtain ⟨a,b⟩ := Q.inside hi
  exact ⟨Q.start.symm.le.trans (Q.mono (Nat.zero_le _) hi.le),lt_of_le_of_lt a b,
    (Q.mono (show i+1 ≤ w from hi) le_rfl).trans Q.stop.le⟩

theorem end_lt (hi : i < w) : Q.pick i < n :=
  lt_of_lt_of_le (Q.inside hi).2 ((Q.bounds hi).2.2.trans Q.end_le)

/-- The whole list of successive block arcs is exactly the old
arc of wheel blocks between the two cuts. -/
theorem whole (W : Wheel G n) :
    arc (fun i => W.run o (Q.cut i) (Q.cut (i+1))) 0 w = W.run o l r := by
  let f i := W.run o (Q.cut i) (Q.cut (i+1))
  have concat (j) (jw : j ≤ w) : arc f 0 j = W.run o l (Q.cut j) := by
    induction j with
    | zero => simp [Wheel.run,arc,indices,Q.start]
    | succ j ih =>
      obtain ⟨a,b,_⟩ := Q.bounds jw
      rw [← arc_add f (Nat.zero_le j) (by omega),arc_single,ih (by omega)]
      exact arc_add _ a b.le
  exact (concat w le_rfl).trans (by rw [Q.stop])

#print axioms select
#print axioms whole

end Parts
end GNRS.Flat
