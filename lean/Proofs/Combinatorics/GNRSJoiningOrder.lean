import Proofs.Combinatorics.GNRSBendHandle
import Proofs.Combinatorics.GNRSGrowJump
import Proofs.Combinatorics.GNRSChannelAnnulusAssign

/-!
# The order type of two strips between the same pair of rims

Read the parent's gates from the cut v. The gates X of the first ring come
first, then the upper ends a of the first strip, the gates Y of the second
ring, and the lower ends b of the first strip. The first strip is planar,
so a increases while b decreases.

A second strip joins X j to Y j. If Y decreases, the two families of chords
form a handle. If Y increases, the chords of the second strip pairwise
cross and form a crosscap, without any use of the first strip.

The columns of the child lie in the first ring, on one side of all X. If
they come after X, move the cut to the first of them. Then the gates X
come last, and again all marks of the pattern come after the child.
-/

namespace GNRS.Bend
open Function

variable {n k l : ℕ} {v : Fin n} {X Y a b : Fin k → Fin n} {rev : Bool}

/-- The chords joining X j to Y j. -/
def paired (X Y : Fin k → Fin n) : Family n :=
  Finset.univ.image fun j => ({X j,Y j} : Chord n)

theorem mem_paired {p : Chord n} : p ∈ paired X Y ↔ ∃ j, p = {X j,Y j} := by
  simp [paired,eq_comm]

theorem marked_paired {z : Fin n} : Marked (paired X Y) z ↔ ∃ j, z = X j ∨ z = Y j := by
  constructor
  · rintro ⟨p,hp,m⟩
    obtain ⟨j,rfl⟩ := mem_paired.mp hp
    exact ⟨j,by simpa using m⟩
  rintro ⟨j,h⟩
  exact ⟨_,mem_paired.mpr ⟨j,rfl⟩,by simpa using h⟩

/-- Two injective families with separate ranges give a matching. -/
theorem paired_matching (hX : Injective X) (hY : Injective Y) (ne : ∀ i j, X i ≠ Y j) :
    Matching (paired X Y) := by
  constructor
  · intro p hp
    obtain ⟨j,rfl⟩ := mem_paired.mp hp
    exact Finset.card_pair (ne j j)
  intro p q hp hq x hx hy
  obtain ⟨i,rfl⟩ := mem_paired.mp hp
  obtain ⟨j,rfl⟩ := mem_paired.mp hq
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy
  have eq : i = j := by
    rcases hx with rfl | rfl <;> rcases hy with h | h
    · exact hX h
    · exact (ne _ _ h).elim
    · exact (ne _ _ h.symm).elim
    exact hY h
  rw [eq]

/-- A pair of blocks, one after the other, as a row of its own family. -/
def pairedRow (first : StrictMono (clock v ∘ X))
    (apart : ∀ i j, clock v (X i) < clock v (Y j)) :
    Row (paired X Y) v k :=
  ⟨X,Y,fun j => mem_paired.mpr ⟨j,rfl⟩,first,apart⟩

theorem injective_of_clock (h : Injective (clock v ∘ X)) : Injective X := h.of_comp

/-- The chords recorded from a second strip: with the first strip if the
two strips are compatible, and alone if the second one is reversed. -/
def recorded (rev : Bool) (X Y a b : Fin k → Fin n) : Family n :=
  if rev then paired X Y ∪ paired a b else paired X Y

/-- The recorded family is a thick crosscap or a thick handle. -/
theorem recorded_pattern (hX : StrictMono (clock v ∘ X)) (hY : Flat.Channel.Sorted v Y rev)
    (ha : StrictMono (clock v ∘ a)) (hb : StrictAnti (clock v ∘ b))
    (xa : ∀ i j, clock v (X i) < clock v (a j)) (ay : ∀ i j, clock v (a i) < clock v (Y j))
    (yb : ∀ i j, clock v (Y i) < clock v (b j)) :
    Matching (recorded rev X Y a b) ∧
      (Crosscap (recorded rev X Y a b) k ∨ Handle (recorded rev X Y a b) k) := by
  have xy (i j) : clock v (X i) < clock v (Y j) := (xa i i).trans (ay i j)
  have ab (i j) : clock v (a i) < clock v (b j) := (ay i i).trans (yb i j)
  have off {x y : Fin n} (h : clock v x < clock v y) : x ≠ y := fun e => h.ne (congrArg _ e)
  have injY : Injective Y := by
    cases rev
    · exact injective_of_clock (StrictMono.injective hY)
    exact injective_of_clock (StrictAnti.injective hY)
  have one := paired_matching (injective_of_clock hX.injective) injY fun i j => off (xy i j)
  cases rev
  · exact ⟨one,.inl ⟨v,pairedRow hX xy,hY⟩⟩
  have two := paired_matching (injective_of_clock ha.injective)
    (injective_of_clock hb.injective) fun i j => off (ab i j)
  refine ⟨one.union two ?_,.inr ⟨v,(pairedRow hX xy).enlarge Finset.subset_union_left,
    (pairedRow ha ab).enlarge Finset.subset_union_right,hY,hb,xa,ay,yb⟩⟩
  intro z hz hz'
  obtain ⟨i,m⟩ := marked_paired.mp hz
  obtain ⟨j,m'⟩ := marked_paired.mp hz'
  rcases m with rfl | rfl <;> rcases m' with e | e
  · exact off (xa i j) e
  · exact off ((xy i i).trans (yb i j)) e
  · exact off (ay j i) e.symm
  exact off (yb i j) e

theorem marked_recorded {z : Fin n} (h : Marked (recorded rev X Y a b) z) :
    ∃ j, z = X j ∨ z = Y j ∨ z = a j ∨ z = b j := by
  cases rev
  · obtain ⟨j,h | h⟩ := marked_paired.mp h
    · exact ⟨j,.inl h⟩
    exact ⟨j,.inr (.inl h)⟩
  obtain ⟨p,hp,m⟩ := h
  rcases Finset.mem_union.mp hp with q | q
  · obtain ⟨j,h | h⟩ := marked_paired.mp ⟨p,q,m⟩
    · exact ⟨j,.inl h⟩
    exact ⟨j,.inr (.inl h)⟩
  obtain ⟨j,h | h⟩ := marked_paired.mp ⟨p,q,m⟩
  · exact ⟨j,.inr (.inr (.inl h))⟩
  exact ⟨j,.inr (.inr (.inr h))⟩

/-- A cut from which all columns c come before every mark, when each mark
is before all of c or after all of c. -/
theorem fresh_cut {c : Fin l → Fin n} {M : Fin n → Prop} (inc : StrictMono (clock v ∘ c))
    (h : ∀ z, M z → (∀ i, clock v z < clock v (c i)) ∨ ∀ i, clock v (c i) < clock v z) :
    ∃ u, StrictMono (clock u ∘ c) ∧ ∀ i z, M z → clock u (c i) < clock u z := by
  rcases Nat.eq_zero_or_pos l with rfl | pos
  · exact ⟨v,inc,fun i => i.elim0⟩
  -- The new cut is just before the first column.
  let s : Fin l := ⟨0,pos⟩
  have start (i : Fin l) : clock v (c s) ≤ clock v (c i) :=
    inc.monotone (show s ≤ i from Nat.zero_le _)
  refine ⟨c s,fun i j ij => clock_rotate (start i) (inc ij),fun i z m => ?_⟩
  rcases h z m with g | g
  · -- z has moved behind all columns.
    rcases (start i).eq_or_lt with e | lt
    · have e' := clock_injective v e
      rw [← e']
      refine (clock_min _ z).lt_of_ne ((clock_injective _).ne fun e => ?_)
      exact (g s).ne (congrArg (clock v) e.symm)
    exact clock_lt_of_between ((between_clock v).mpr (.inr (.inr ⟨g s,lt⟩)))
  exact clock_rotate (start i) (g i)

/-- The cut for the recorded family, on either side of the gates X. -/
theorem recorded_cut {c : Fin l → Fin n} (inc : StrictMono (clock v ∘ c))
    (side : (∀ i j, clock v (c i) < clock v (X j)) ∨ ∀ i j, clock v (X j) < clock v (c i))
    (ca : ∀ i j, clock v (c i) < clock v (a j)) (ay : ∀ i j, clock v (a i) < clock v (Y j))
    (yb : ∀ i j, clock v (Y i) < clock v (b j)) :
    ∃ u, StrictMono (clock u ∘ c) ∧
      ∀ i z, Marked (recorded rev X Y a b) z → clock u (c i) < clock u z := by
  refine fresh_cut inc fun z m => ?_
  obtain ⟨j,rfl | rfl | rfl | rfl⟩ := marked_recorded m
  · exact side.elim (fun h => .inr fun i => h i j) fun h => .inl fun i => h i j
  · exact .inr fun i => (ca i j).trans (ay j j)
  · exact .inr fun i => ca i j
  exact .inr fun i => ((ca i j).trans (ay j j)).trans (yb j j)

#print axioms paired_matching
#print axioms recorded_pattern
#print axioms fresh_cut
#print axioms recorded_cut

end GNRS.Bend
