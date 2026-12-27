import Proofs.Combinatorics.GNRSChordArc

/-!
# Using an arc of the inner rim as a bridge

Each arc includes both end cells and can be traversed in either
direction. The construction uses horizontal edges at depth zero.
-/

namespace GNRS.Chord
open SimpleGraph Bend Grid.Route

variable {n p : ℕ} {V : Type*} {G : SimpleGraph V} {M : Family n}
  {o u v : Fin n} {S T : Set (Fin n)} (A : Annulus G M p)

/-- All rim cells over a set of sites. -/
def rim (A : Annulus G M p) (S : Set (Fin n)) : Set V :=
  {x | ∃ z ∈ S, x ∈ A.cell z 0}

lemma sub_rim (hu : u ∈ S) : A.cell u 0 ⊆ rim A S := fun _ h ↦ ⟨u, hu, h⟩

lemma rim_disjoint (h : Disjoint S T) : Disjoint (rim A S) (rim A T) := by
  apply Set.disjoint_left.mpr
  rintro x ⟨a, ha, hx⟩ ⟨b, hb, hy⟩
  have ne : a ≠ b := fun e ↦ Set.disjoint_left.mp h ha (e.symm ▸ hb)
  exact Set.disjoint_left.mp (A.dis (by omega) (by omega) (Or.inl ne)) hx hy

/-- A two-mark bank splits a nontrivial interval into its half-open
initial part and the final cell. These two strips are adjacent. -/
private lemma rim_asc (h : clock o u < clock o v) :
    (G.induce (rim A (arc o u v))).Connected := by
  let X : Bank o true 1 := {
    mark := fun i ↦ if i = 0 then u else v
    inc := by
      intro i j hij hj
      have hi : i = 0 := by omega
      have hj' : j = 1 := by omega
      simpa [hi, hj', coord] using h }
  have eq : rim A (arc o u v) = A.strip X 0 0 ∪ A.strip X 1 0 := by
    ext x
    simp only [rim, arc, Set.mem_ofPred_eq, min_eq_left h.le, max_eq_right h.le,
      Annulus.strip, X, Bank.stop, coord, Set.mem_union]
    norm_num
    constructor
    · rintro ⟨z, ⟨hz, hz'⟩, hx⟩
      rcases hz'.eq_or_lt with e | e
      · exact Or.inr ⟨z, e.ge, e.le, hx⟩
      · exact Or.inl ⟨z, hz, by omega, hx⟩
    · rintro (⟨z, hz, hz', hx⟩ | ⟨z, hz, hz', hx⟩)
      · exact ⟨z, ⟨hz, by omega⟩, hx⟩
      · exact ⟨z, ⟨by omega, hz'⟩, hx⟩
  rw [eq]
  obtain ⟨x, hx, y, hy, e⟩ := A.strip_horiz X (i := 0) (r := 0) (by omega) (by omega)
  exact connected_induce_union (A.strip_conn X (by omega) (by omega)).preconnected
    (A.strip_conn X (by omega) (by omega)).preconnected hx hy e

/-- The interval joining the two distant contacts is connected even
if the contacts coincide. -/
lemma rim_arc (o u v : Fin n) : (G.induce (rim A (arc o u v))).Connected := by
  rcases lt_trichotomy (clock o u) (clock o v) with h | h | h
  · exact rim_asc A h
  · have eq : rim A (arc o u v) = A.cell u 0 := by
      ext x
      constructor
      · rintro ⟨z, ⟨hz, hz'⟩, hx⟩
        have : z = u := clock_injective o (by omega)
        exact this ▸ hx
      · exact fun hx ↦ sub_rim A (arc_left o u v) hx
    rw [eq]
    exact A.conn u (by omega)
  · rw [arc_comm]
    exact rim_asc A h

variable {f : Bool} {q i r : ℕ}

/-- A bank, read in either direction, lies between its two extreme
marks in clockwise order. -/
private lemma in_hull (X : Bank o f (2*q)) (hi : i < 4*q)
    (lo : coord o f (X.mark i) ≤ coord o f u) (up : coord o f u ≤ X.stop i) :
    u ∈ arc o (X.mark 0) (X.mark (4*q-1)) := by
  have first : coord o f (X.mark 0) ≤ coord o f (X.mark i) := by
    rcases (Nat.zero_le i).eq_or_lt with h | h
    · exact h ▸ le_rfl
    · exact (X.inc h (by omega)).le
  obtain ⟨j, hj, hj'⟩ := X.hi (show i < 2 * (2*q) by omega)
  have last : coord o f (X.mark j) ≤ coord o f (X.mark (4*q-1)) := by
    rcases (show j ≤ 4*q-1 by omega).eq_or_lt with h | h
    · exact h ▸ le_rfl
    · exact (X.inc h (by omega)).le
  have h1 := first.trans lo
  have h2 := up.trans (hj'.trans last)
  unfold arc
  simp only [Set.mem_ofPred_eq]
  cases f
  · have h3 : clock o u ≤ clock o (X.mark 0) := le_of_not_gt
      fun h ↦ h1.not_gt (coord_false_lt.mpr h)
    have h4 : clock o (X.mark (4*q-1)) ≤ clock o u := le_of_not_gt
      fun h ↦ h2.not_gt (coord_false_lt.mpr h)
    exact ⟨(min_le_right _ _).trans h4, h3.trans (le_max_left _ _)⟩
  · exact ⟨(min_le_left _ _).trans h1, h2.trans (le_max_right _ _)⟩

/-- Avoidance of the closed bank interval keeps the bridge outside
every contracted strip of that bank. -/
lemma rim_off (X : Bank o f (2*q)) (hi : i < 4*q) (hr : r ≤ 2*p)
    (h : Disjoint S (arc o (X.mark 0) (X.mark (4*q-1)))) :
    Disjoint (rim A S) (A.strip X i r) := by
  apply Set.disjoint_left.mpr
  rintro x ⟨a, ha, hx⟩ ⟨b, hb, hb', hy⟩
  have ne : a ≠ b := fun e ↦
    Set.disjoint_left.mp h ha (e.symm ▸ in_hull X hi hb hb')
  exact Set.disjoint_left.mp (A.dis (by omega) hr (Or.inl ne)) hx hy

/-- A contact in a half-open slot belongs to the correct union of
the two strips, with no restriction on its choice of bank. -/
lemma slot_sub (B : JumpBlocks M o f q) (hi : i+1 < 4*q) (hu : slot B i u) :
    A.cell u 0 ⊆ B.both A i := by
  intro x hx
  rcases hu with ⟨lo, up⟩ | ⟨lo, up⟩
  · have h := B.X.next (show i+1 < 2*(2*q) by omega)
    change B.X.stop i + 1 = clock o (B.X.mark (i+1)) at h
    exact Or.inl ⟨u, lo, show clock o u ≤ B.X.stop i by omega, hx⟩
  · have h := B.Y.next (show i+1 < 2*(2*q) by omega)
    exact Or.inr ⟨u, lo, by omega, hx⟩

#print axioms rim
#print axioms sub_rim
#print axioms rim_disjoint
#print axioms rim_asc
#print axioms rim_arc
#print axioms in_hull
#print axioms rim_off
#print axioms slot_sub

end GNRS.Chord
