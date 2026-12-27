import Proofs.Combinatorics.GNRSChordRank
import Proofs.Combinatorics.GNRSChordArc

/-!
# Assigning consecutive rungs to the chosen sites

A free site of rank `k` lies between rungs `k-1` and `k` on its own
bank. With successive ranks at least two apart the assigned rungs
are all distinct and in the required order. An arc on one bank whose
two endpoints lie entirely before or entirely after these choices
in rank order misses the active intervals of both banks.
-/

namespace GNRS.Chord.Rungs
open Bend

variable {n w : ℕ} {M : Family n} {o y z : Fin n} {f : Bool}
  (R : Rungs M o f w)

/-- On the first bank a rung index below the rank describes an
endpoint strictly before the site. -/
lemma left_after (hz : clock o z < clock o R.cut)
    (i : Fin w) (hi : i.val < R.rank z) :
    clock o (R.x i) < clock o z :=
  (R.inside_left hz i).mp ((R.inside_iff z i).mpr hi)

/-- At or above the rank, freeness makes the opposite comparison strict. -/
lemma left_before (free : R.free z) (hz : clock o z < clock o R.cut)
    (i : Fin w) (hi : R.rank z ≤ i.val) :
    clock o z < clock o (R.x i) := by
  refine lt_of_le_of_ne (le_of_not_gt ?_) ((clock_injective o).ne (free i).1)
  exact fun h ↦ hi.not_gt ((R.inside_iff z i).mp ((R.inside_left hz i).mpr h))

/-- On the other bank we must compare in the oriented coordinates. -/
lemma right_after (hz : clock o R.cut ≤ clock o z)
    (i : Fin w) (hi : i.val < R.rank z) :
    coord o f (R.y i) < coord o f z :=
  (R.inside_right hz i).mp ((R.inside_iff z i).mpr hi)

/-- A free site strictly precedes every rung at or above its rank
in the oriented coordinates on the second bank. -/
lemma right_before (free : R.free z) (hz : clock o R.cut ≤ clock o z)
    (i : Fin w) (hi : R.rank z ≤ i.val) :
    coord o f z < coord o f (R.y i) := by
  refine lt_of_le_of_ne (le_of_not_gt ?_) ((coord_injective o f).ne (free i).2)
  exact fun h ↦ hi.not_gt ((R.inside_iff z i).mp ((R.inside_right hz i).mpr h))

/-- Directed comparisons of all four endpoint pairs imply disjointness
of the closed intervals, whichever way the coordinates are read. -/
private lemma arc_before (f : Bool) {a b : Fin n}
    (ya : coord o f y < coord o f a) (yb : coord o f y < coord o f b)
    (za : coord o f z < coord o f a) (zb : coord o f z < coord o f b) :
    Disjoint (arc o y z) (arc o a b) := by
  apply Set.disjoint_left.mpr
  rintro x ⟨hx, hx'⟩ ⟨hy, hy'⟩
  cases f
  · rw [coord_false_lt] at ya yb za zb
    omega
  · simp only [coord, ↓reduceIte] at ya yb za zb
    omega

/-- A remote pair lies on one bank. The cut separates it from the
opposite bank. Rank comparisons separate it from its own bank's
active interval between the two extreme rungs. -/
private lemma remote_off (a b : Fin w) (ab : a ≤ b)
    (fy : R.free y) (fz : R.free z)
    (same : clock o y < clock o R.cut ↔ clock o z < clock o R.cut)
    (far : (R.rank y ≤ a.val ∧ R.rank z ≤ a.val) ∨
      (b.val < R.rank y ∧ b.val < R.rank z)) :
    Disjoint (arc o y z) (arc o (R.x a) (R.x b)) ∧
      Disjoint (arc o y z) (arc o (R.y a) (R.y b)) := by
  have ab' : a.val ≤ b.val := ab
  by_cases hy : clock o y < clock o R.cut
  · have hz := same.mp hy
    refine ⟨?_, arc_before true (hy.trans_le (R.right a)) (hy.trans_le (R.right b))
      (hz.trans_le (R.right a)) (hz.trans_le (R.right b))⟩
    rcases far with ⟨h, k⟩ | ⟨h, k⟩
    · exact arc_before true (R.left_before fy hy a h) (R.left_before fy hy b (h.trans ab'))
        (R.left_before fz hz a k) (R.left_before fz hz b (k.trans ab'))
    · exact (arc_before true (R.left_after hy a (ab'.trans_lt h))
        (R.left_after hz a (ab'.trans_lt k)) (R.left_after hy b h)
        (R.left_after hz b k)).symm
  · have hz := le_of_not_gt (mt same.mpr hy)
    have hy' := le_of_not_gt hy
    refine ⟨(arc_before true ((R.left a).trans_le hy') ((R.left a).trans_le hz)
      ((R.left b).trans_le hy') ((R.left b).trans_le hz)).symm, ?_⟩
    rcases far with ⟨h, k⟩ | ⟨h, k⟩
    · exact arc_before f (R.right_before fy hy' a h) (R.right_before fy hy' b (h.trans ab'))
        (R.right_before fz hz a k) (R.right_before fz hz b (k.trans ab'))
    · exact (arc_before f (R.right_after hy' a (ab'.trans_lt h))
        (R.right_after hz a (ab'.trans_lt k)) (R.right_after hy' b h)
        (R.right_after hz b k)).symm

variable {q : ℕ}

/-- Pick a subsequence of rungs without changing either orientation.
The two functions of natural numbers may take arbitrary values outside
the range of assigned rungs. -/
def blocks (I : Fin (4*q) → Fin w) (inc : StrictMono I) :
    JumpBlocks M o f q where
  X := {
    mark := fun j ↦ if h : j < 4*q then R.x (I ⟨j,h⟩) else o
    inc := by
      intro i j ij hj
      rw [dite_eq_left (show i < 4*q by omega), dite_eq_left (show j < 4*q by omega)]
      exact R.first (inc ij) }
  Y := {
    mark := fun j ↦ if h : j < 4*q then R.y (I ⟨j,h⟩) else o
    inc := by
      intro i j ij hj
      rw [dite_eq_left (show i < 4*q by omega), dite_eq_left (show j < 4*q by omega)]
      exact R.second (inc ij) }
  sep i j hi hj := by
    simp only [dite_eq_left hi, dite_eq_left hj]
    exact (R.left _).trans_le (R.right _)
  rung i hi := by
    -- Here each strip starts at the endpoint of its own rung.
    refine ⟨_, _, ?_, le_rfl, Bank.lo _ _, le_rfl, Bank.lo _ _⟩
    simp only [dite_eq_left hi]
    exact R.chord _

/-- Any two successive chosen rungs bracketing the rank enclose
the site in a slot, even if it lies on the reversed bank. -/
lemma block_slot (I : Fin (4*q) → Fin w) (inc : StrictMono I)
    (j : ℕ) (hj : j+1 < 4*q) (free : R.free z)
    (lo : (I ⟨j, by omega⟩).val < R.rank z)
    (hi : R.rank z ≤ (I ⟨j+1,hj⟩).val) :
    slot (R.blocks I inc) j z := by
  simp only [slot, blocks, dite_eq_left hj, dite_eq_left (show j < 4*q by omega)]
  rcases lt_or_ge (clock o z) (clock o R.cut) with h | h
  · exact Or.inl ⟨(R.left_after h _ lo).le, R.left_before free h _ hi⟩
  · exact Or.inr ⟨(R.right_after h _ lo).le, R.right_before free h _ hi⟩

/-- List the two adjacent indices at each selected site, with bounded
range and strict increase between the pairs. -/
private lemma rung_indices (u : Fin (2*q) → Fin n)
    (bounds : ∀ i, 2 ≤ R.rank (u i) ∧ R.rank (u i) + 2 ≤ w)
    (gap : ∀ i j, i < j → R.rank (u i)+2 ≤ R.rank (u j)) :
    ∃ I : Fin (4*q) → Fin w, StrictMono I ∧ ∀ j,
      (I j).val = R.rank (u ⟨j.val / 2, by omega⟩) - 1 + j.val % 2 := by
  let atSite (j : Fin (4*q)) : Fin (2*q) := ⟨j.val / 2, by omega⟩
  let I (j : Fin (4*q)) : Fin w :=
    ⟨R.rank (u (atSite j)) - 1 + j.val % 2, by
      obtain ⟨_, h⟩ := bounds (atSite j)
      omega⟩
  refine ⟨I, ?_, fun _ ↦ rfl⟩
  intro i j ij
  change R.rank (u (atSite i)) - 1 + i.val % 2 < R.rank (u (atSite j)) - 1 + j.val % 2
  by_cases he : i.val / 2 = j.val / 2
  · have eq : atSite i = atSite j := Fin.ext he
    rw [eq]
    omega
  · have h := gap (atSite i) (atSite j) (show i.val / 2 < j.val / 2 by omega)
    have := (bounds (atSite i)).1
    omega

/-- Reserve two consecutive rungs per site. In addition to slot
membership, keep the promise that a remote interval on either bank
can be used without meeting any strip of this ladder. -/
theorem slots (hq : 0 < q) (u : Fin (2*q) → Fin n) (free : ∀ i, R.free (u i))
    (bounds : ∀ i, 2 ≤ R.rank (u i) ∧ R.rank (u i) + 2 ≤ w)
    (gap : ∀ i j, i < j → R.rank (u i)+2 ≤ R.rank (u j)) :
    ∃ S : JumpBlocks M o f q, (∀ i, slot S (2*i.val) (u i)) ∧
      ∀ y z, R.free y → R.free z →
        (clock o y < clock o R.cut ↔ clock o z < clock o R.cut) →
        ((∀ i, R.rank y + 2 ≤ R.rank (u i) ∧ R.rank z + 2 ≤ R.rank (u i)) ∨
          (∀ i, R.rank (u i) + 2 ≤ R.rank y ∧ R.rank (u i) + 2 ≤ R.rank z)) →
        Disjoint (arc o y z) (arc o (S.X.mark 0) (S.X.mark (4*q-1))) ∧
          Disjoint (arc o y z) (arc o (S.Y.mark 0) (S.Y.mark (4*q-1))) := by
  obtain ⟨I, inc, eq⟩ := R.rung_indices u bounds gap
  refine ⟨R.blocks I inc, ?_, ?_⟩
  · intro i
    have hi := (bounds i).1
    apply R.block_slot I inc (2*i.val) (by omega) (free i)
    · rw [eq]
      have e : (⟨2*i.val/2, by omega⟩ : Fin (2*q)) = i := Fin.ext (by simp)
      rw [e]
      dsimp only
      omega
    · rw [eq]
      have e : (⟨(2*i.val+1)/2, by omega⟩ : Fin (2*q)) = i := Fin.ext (by simp; omega)
      rw [e]
      dsimp only
      omega
  · intro y z fy fz same far
    let a : Fin (4*q) := ⟨0, by omega⟩
    let b : Fin (4*q) := ⟨4*q-1, by omega⟩
    simp only [blocks, dite_eq_left (show 0 < 4*q by omega),
      dite_eq_left (show 4*q-1 < 4*q by omega)]
    apply R.remote_off (I a) (I b) (inc.monotone (show a ≤ b from Nat.zero_le _)) fy fz same
    rcases far with low | high
    · left
      obtain ⟨hy, hz⟩ := low ⟨a.val/2, by omega⟩
      rw [eq]
      omega
    · right
      obtain ⟨hy, hz⟩ := high ⟨b.val/2, by omega⟩
      rw [eq]
      omega

#print axioms left_after
#print axioms left_before
#print axioms right_after
#print axioms right_before
#print axioms arc_before
#print axioms remote_off
#print axioms blocks
#print axioms block_slot
#print axioms rung_indices
#print axioms slots

end GNRS.Chord.Rungs
