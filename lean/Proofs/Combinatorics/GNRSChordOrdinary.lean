import Proofs.Combinatorics.GNRSChordTarget

/-!
# Ordering the base chords of an ordinary leap

Keep the specified cuts and enumerate every chord of the planar
transaction in first-bank order. The other ends must occur in
reverse order. For two ports away from the base endpoints, counting
the chords that separate the ports is the same as counting the
listed rungs that contain exactly one port on their open arc.
The major-end assignment of the original leap then gives the
designated endpoint of each indexed jump.
-/

namespace GNRS.Chord
open Bend Finset
open scoped Classical

variable {n k l : ℕ} {P Q M : Family n} {o c x y a b : Fin n}

/-- The two choices of orientation for a separating chord put
opposite ports inside its open arc. Conversely, if just one port
is inside, the other lies strictly in the complementary arc. -/
private lemma separates_iff (ab : a ≠ b) (hx : x ≠ a ∧ x ≠ b) (hy : y ≠ a ∧ y ≠ b) :
    Separates {a,b} x y ↔ ¬ (Between a x b ↔ Between a y b) := by
  constructor
  · rintro ⟨u,hu,v,hv,h₁,h₂⟩ same
    simp only [mem_insert,mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact h₁.exclude h₂
    · obtain ⟨inside,out⟩ := h₁.cross h₂
      exact out.exclude (same.mpr inside)
    · obtain ⟨out,inside⟩ := h₁.cross h₂
      exact out.exclude (same.mp inside)
    · exact h₁.exclude h₂
  intro diff
  by_cases inside : Between a x b
  · have outside := Between.of_not_reverse ab.symm hy.2.symm hy.1
      (fun h => diff (iff_of_true inside h))
    obtain ⟨u,v⟩ := inside.cross outside
    exact ⟨b,by simp,a,by simp,u,v⟩
  have other : Between a y b := Classical.byContradiction fun no => diff (iff_of_false inside no)
  have outside := Between.of_not_reverse ab.symm hx.2.symm hx.1 inside
  obtain ⟨u,v⟩ := other.cross outside
  exact ⟨a,by simp,b,by simp,v,u⟩

/-- For ordinary rungs, the offset separating the two banks changes
no comparisons in the circular order read from `o`. -/
private lemma inside_ordinary {w : ℕ} (R : Rungs M o false w) (x : Fin n) (i : Fin w) :
    R.inside x i ↔ Between (R.x i) x (R.y i) := by
  have left := R.left i
  have right := R.right i
  have bound : clock o (R.x i) < 2*n := by unfold clock; split <;> omega
  rw [between_clock_of_lt (left.trans_le right)]
  simp only [Rungs.inside,Rungs.position,left,ite_true,ite_eq_right right.not_gt,
    Bool.not_false,coord]
  split <;> omega

/-- Enumerating all base chords neither repeats nor omits any
separation. This includes the empty base and coincident test ports. -/
private lemma distance_eq (R : Rungs M o false P.card)
    (full : P = univ.image fun i => ({R.x i,R.y i} : Bend.Chord n))
    (hx : R.free x) (hy : R.free y) : leapDistance P x y = R.distance x y := by
  let e (i : Fin P.card) := ({R.x i,R.y i} : Bend.Chord n)
  have eq : P = univ.image e := full
  have inj : Function.Injective e := by
    have size : (univ.image e).card = (univ : Finset (Fin P.card)).card := by
      rw [← eq,card_univ,Fintype.card_fin]
    exact fun i j h => (card_image_iff.mp size) (mem_univ i) (mem_univ j) h
  unfold leapDistance
  conv_lhs => rw [eq,filter_image,card_image_of_injective _ inj]
  apply congrArg Finset.card
  apply filter_congr
  intro i _
  have ne : R.x i ≠ R.y i := fun he =>
    ((R.left i).trans_le (R.right i)).ne (congrArg (clock o) he)
  rw [inside_ordinary,inside_ordinary]
  exact separates_iff ne (hx i) (hy i)

/-- Apply the two-bank Erdős–Szekeres lemma with increasing length
two. An increasing pair contradicts planarity, forcing a decreasing
row containing every chord. No nonemptiness hypothesis is needed. -/
private lemma base_row (matching : Matching P) (planar : Planar P) (banks : Banks P o c) :
    ∃ A : Row P o P.card, A.Down ∧
      ∀ i, clock o (A.x i) < clock o c ∧ clock o c ≤ clock o (A.y i) := by
  by_cases empty : P.card = 0
  · rw [empty]
    exact ⟨⟨Fin.elim0,Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩,
      fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  rcases banks.es matching (show 1 ≤ 2 by omega) (show 1 ≤ P.card by omega) (by omega)
    with ⟨A,up,_⟩ | sorted
  · have lt : (0 : Fin 2) < 1 := by decide
    have first : Between (A.x 0) (A.x 1) (A.y 0) :=
      (between_clock_of_lt (A.apart 0 0)).mpr ⟨A.first lt,A.apart 1 0⟩
    have second : Between (A.y 0) (A.y 1) (A.x 0) :=
      (between_clock o).mpr (.inr (.inr ⟨A.apart 0 0,up lt⟩))
    exact (planar _ (A.chord 0) _ (by simp) _ (by simp) _ (A.chord 1) _
      (by simp) _ (by simp) first second).elim
  exact sorted

/-- Keep the specified cut and record the exact family represented
by the list. This equality also rules out a repeated rung. -/
private lemma base_rungs (hp : P ⊆ M) (matching : Matching P)
    (planar : Planar P) (banks : Banks P o c) :
    ∃ R : Rungs M o false P.card, R.cut = c ∧
      P = univ.image fun i => ({R.x i,R.y i} : Bend.Chord n) := by
  obtain ⟨A,down,sides⟩ := base_row matching planar banks
  let R : Rungs M o false P.card :=
    ⟨c,A.x,A.y,fun i => hp (A.chord i),fun i => (sides i).1,fun i => (sides i).2,
      A.first,fun _ _ h => coord_false_lt.mpr (down h)⟩
  exact ⟨R,rfl,(Finset.eq_of_subset_of_card_le A.sub A.size.ge).symm⟩

/-- Orient each extra chord using its given major endpoint, and
enumerate exactly the extra family. Disjointness of the two families
and the matching property together make every jump endpoint free. -/
private lemma indexed (hq : Q ⊆ M) (leap : Bend.Leap P Q k l)
    (R : Rungs M o false P.card)
    (full : P = univ.image fun i => ({R.x i,R.y i} : Bend.Chord n)) :
    Nonempty (Jumps R k l) := by
  obtain ⟨major,chosen,spaced⟩ := leap.major
  let e : Fin k ≃ Q := (Fintype.equivFinOfCardEq ((Fintype.card_coe Q).trans leap.card)).symm
  let q (i : Fin k) := (e i).val
  let t (i : Fin k) := major (q i)
  have member (i) : q i ∈ Q := (e i).property
  have eq_of_same {i j} (h : q i = q j) : i = j := e.injective (Subtype.ext h)
  have mt (i) : t i ∈ q i := chosen _ (member i)
  have inFamily (i) : q i ∈ P ∪ Q := mem_union_right _ (member i)
  choose s ms diff using fun i => leap.matching.other (inFamily i) (mt i)
  have unique {i j} {x} (hx : x ∈ q i) (hy : x ∈ q j) : i = j :=
    eq_of_same (leap.matching.unique (inFamily i) (inFamily j) hx hy)
  have free {i x} (hx : x ∈ q i) : R.free x := by
    intro j
    let p : Bend.Chord n := {R.x j,R.y j}
    have base : p ∈ P := (congrArg (fun U => p ∈ U) full).mpr (mem_image_of_mem _ (mem_univ j))
    have out : x ∉ p := by
      intro inside
      have eq := leap.matching.unique (mem_union_left Q base) (inFamily i) inside hx
      exact Finset.disjoint_left.mp leap.disjoint base (eq.symm ▸ member i)
    simpa [p] using out
  refine ⟨⟨s,t,?_,?_,?_,?_,fun i => free (ms i),fun i => free (mt i),?_,?_⟩⟩
  · intro i
    rw [← leap.matching.pair (inFamily i) (ms i) (mt i) (diff i).symm]
    exact hq (member i)
  · exact fun i j h => unique (ms i) (h.symm ▸ ms j)
  · exact fun i j h => unique (mt i) (h.symm ▸ mt j)
  · intro i j h
    have eq : i = j := unique (ms i) (h.symm ▸ mt j)
    subst j
    exact diff i h.symm
  · intro i
    rw [← distance_eq R full (free (ms i)) (free (mt i))]
    exact leap.long _ (member i) _ (ms i) _ (mt i) (diff i).symm
  intro i j ne
  rw [← distance_eq R full (free (mt i)) (free (mt j))]
  exact spaced _ (member i) _ (member j) (fun eq => ne (eq_of_same eq))

/-- Preserve the caller's choice of both cuts.
The specified second cut is needed when undoing a bank reversal. -/
theorem of_banks (hp : P ⊆ M) (hq : Q ⊆ M) (leap : Bend.Leap P Q k l)
    (banks : Banks P o c) :
    ∃ (w : ℕ) (R : Rungs M o false w), R.cut = c ∧ Nonempty (Jumps R k l) := by
  obtain ⟨R,cut,full⟩ := base_rungs hp (leap.matching.mono subset_union_left) leap.planar banks
  exact ⟨_,R,cut,indexed hq leap R full⟩

/-- Convert an ordinary leap on two subfamilies to the ordered
form on the ambient family, with both parameters unchanged. -/
theorem of_ordinary (hp : P ⊆ M) (hq : Q ⊆ M) (leap : Bend.Leap P Q k l) :
    GNRS.Chord.Leap M false k l := by
  obtain ⟨o,c,banks⟩ := leap.transaction
  obtain ⟨w,R,_,jumps⟩ := of_banks hp hq leap banks
  exact ⟨o,w,R,jumps⟩

#print axioms of_banks
#print axioms of_ordinary
end GNRS.Chord
