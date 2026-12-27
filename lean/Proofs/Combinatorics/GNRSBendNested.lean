import Proofs.Combinatorics.GNRSBendES

/-!
# Extracting nested crosses or a handle from separated pairs

We work with pairs of crossing chords, in disjoint intervals on the
first bank, with no separation condition on the second bank. Two
Erdős–Szekeres selections either expose a crosscap or arrange both
lists of second endpoints in decreasing order. In the latter case one
wide overlap gives a handle. If there is no such overlap, a regularly
spaced subsequence gives nested crosses.

In particular, neither a bound on the length of the overlaps nor a
dichotomy between short and long witnesses is needed here.
-/

namespace GNRS.Bend

variable {n k l m q : ℕ} {M N : Family n} {o a b c d : Fin n}

/-- Distinct first endpoints in the same bank force distinct partners
in a matching. -/
theorem Matching.partner_ne (hm : Matching M) (ac : ({a,c} : Chord n) ∈ M)
    (bd : ({b,d} : Chord n) ∈ M) (ab : a ≠ b) (ad : a ≠ d) : c ≠ d := by
  rintro rfl
  have eq := hm.unique ac bd (show c ∈ ({a,c} : Chord n) by simp) (by simp)
  have h : a ∈ ({b,c} : Chord n) := by rw [← eq]; simp
  simp only [Finset.mem_insert,Finset.mem_singleton] at h
  exact h.elim ab ad

/-- Pairs of crosses with their first endpoints in disjoint successive
slots. Each i contributes the two chords ac and bd. -/
structure CrossPairs (M : Family n) (o : Fin n) (m : ℕ) where
  a : Fin m → Fin n
  b : Fin m → Fin n
  c : Fin m → Fin n
  d : Fin m → Fin n
  ac : ∀ i, ({a i,c i} : Chord n) ∈ M
  bd : ∀ i, ({b i,d i} : Chord n) ∈ M
  ab : ∀ i, clock o (a i) < clock o (b i)
  cd : ∀ i, clock o (c i) < clock o (d i)
  gap : ∀ ⦃i j⦄, i < j → clock o (b i) < clock o (a j)
  banks : ∀ i j, clock o (b i) < clock o (c j)

/-- The pairs are in reverse order on the second bank, with the same
internal order in each pair. Exactly the two chords of each pair cross. -/
def Nested (M : Family n) (q : ℕ) : Prop :=
  ∃ o, ∃ A : CrossPairs M o q, ∀ i j, i < j → clock o (A.d j) < clock o (A.c i)

namespace CrossPairs

variable (A : CrossPairs M o m)

/-- Retaining a subsequence preserves the inequalities between slots. -/
def select (f : Fin l → Fin m) (inc : StrictMono f) : CrossPairs M o l where
  a := A.a ∘ f
  b := A.b ∘ f
  c := A.c ∘ f
  d := A.d ∘ f
  ac i := A.ac (f i)
  bd i := A.bd (f i)
  ab i := A.ab (f i)
  cd i := A.cd (f i)
  gap _ _ ij := A.gap (inc ij)
  banks i j := A.banks (f i) (f j)

/-- Take the first chord of each pair. -/
def left : Row M o m where
  x := A.a
  y := A.c
  chord := A.ac
  first i _ ij := (A.ab i).trans (A.gap ij)
  apart i j := (A.ab i).trans (A.banks i j)

/-- Take the second chord of each pair. -/
def right : Row M o m where
  x := A.b
  y := A.d
  chord := A.bd
  first _ j ij := (A.gap ij).trans (A.ab j)
  apart i j := (A.banks i j).trans (A.cd j)

end CrossPairs

/-- An ordered subsequence of a prescribed row, rather than an
unordered subfamily. This permits repeated selection on aligned rows. -/
theorem Row.ordered_subrow (A : Row M o m) (hm : Matching M)
    (hk : 1 ≤ k) (hl : 1 ≤ l) (large : (k-1)*(l-1) < m) :
    Crosscap M k ∨ ∃ f : Fin l → Fin m, ∃ inc : StrictMono f, (A.select f inc).Down := by
  have iy : Function.Injective (clock o ∘ A.y) := by
    intro i j eq
    by_contra ne
    have first : A.x i ≠ A.x j :=
      fun e => ne (A.first.injective (congrArg (clock o) e))
    exact hm.partner_ne (A.chord i) (A.chord j) first (A.distinct _ _) (clock_injective o eq)
  have bound : (k-1)*(l-1) < Fintype.card (Fin m) := by rw [Fintype.card_fin]; exact large
  have ix : Function.Injective (fun i : Fin m => i.val) := Fin.val_injective
  rcases finite_es _ _ ix iy hk hl bound with ⟨f,inc,up⟩ | ⟨f,inc,down⟩
  · exact .inl ⟨o,A.select f (fun _ _ ij => inc ij),up⟩
  exact .inr ⟨f,fun _ _ ij => inc ij,down⟩

namespace CrossPairs

variable (A : CrossPairs M o m)

/-- If two slots far apart overlap on the second bank, the first k
left chords and the next k right chords span a complete handle. Indeed
every selected c precedes every selected d. -/
theorem handle_of_overlap (leftDown : A.left.Down) (rightDown : A.right.Down)
    {i j : Fin m} (wide : i.val + 2*k ≤ j.val)
    (overlap : clock o (A.c i) < clock o (A.d j)) : Handle M k := by
  let f (t : Fin k) : Fin m := ⟨i.val+t.val,by omega⟩
  let g (t : Fin k) : Fin m := ⟨i.val+k+t.val,by omega⟩
  have fp (t : Fin k) : (f t).val = i.val+t.val := rfl
  have gp (t : Fin k) : (g t).val = i.val+k+t.val := rfl
  have fi : StrictMono f := by
    intro s t st
    exact (show (f s).val < (f t).val by rw [fp,fp]; omega)
  have gi : StrictMono g := by
    intro s t st
    exact (show (g s).val < (g t).val by rw [gp,gp]; omega)
  refine ⟨o,A.left.select f fi,A.right.select g gi,fun _ _ h => leftDown (fi h),
    fun _ _ h => rightDown (gi h),?_,fun s t => A.banks (g s) (f t),?_⟩
  · intro s t
    have less : f s < g t := by have := fp s; have := gp t; omega
    exact ((A.ab (f s)).trans (A.gap less)).trans (A.ab (g t))
  intro s t
  have early : i ≤ f s := by have := fp s; omega
  have late : g t ≤ j := by have := gp t; omega
  exact lt_of_le_of_lt (leftDown.antitone early)
    (lt_of_lt_of_le overlap (rightDown.antitone late))

/-- In the absence of a handle, every 2k-th slot gives the two chords
of one cross in a nested family. -/
theorem handle_or_nested (hm : Matching M) (leftDown : A.left.Down)
    (rightDown : A.right.Down) (hk : 1 ≤ k) (space : 2*k*q ≤ m) :
    Handle M k ∨ Nested M q := by
  by_cases handle : Handle M k
  · exact .inl handle
  have step : 0 < 2*k := by omega
  let f (i : Fin q) : Fin m := ⟨2*k*i.val,
    lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left i.isLt step) space⟩
  have inc : StrictMono f := fun _ _ ij => Nat.mul_lt_mul_of_pos_left ij step
  refine .inr ⟨o,A.select f inc,?_⟩
  intro i j ij
  have wide : (f i).val + 2*k ≤ (f j).val := by
    change 2*k*i.val + 2*k ≤ 2*k*j.val
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ ij
  have neq : A.c (f i) ≠ A.d (f j) := by
    have cmp := ((A.ab (f i)).trans (A.gap (inc ij))).trans (A.ab (f j))
    exact hm.partner_ne (A.ac (f i)) (A.bd (f j))
      (fun eq => cmp.ne (congrArg (clock o) eq))
      (fun eq => ((A.ab (f i)).trans (A.right.apart (f i) (f j))).ne (congrArg (clock o) eq))
  exact lt_of_le_of_ne (le_of_not_gt (fun h =>
    handle (A.handle_of_overlap leftDown rightDown wide h))) ((clock_injective o).ne neq.symm)

/-- Number of slots sufficient for thickness k or q nested crosses.
Two rounds of Erdős–Szekeres precede the regular spacing argument. -/
def threshold (k q : ℕ) := (k-1)*((k-1)*(2*k*q-1))+1

include A in
/-- From separated crossing pairs on one bank we obtain a crosscap,
a handle, or a nested family. No order is required between the slots
on the second bank. -/
theorem extract (hm : Matching M) (hk : 1 ≤ k) (hq : 1 ≤ q)
    (large : threshold k q ≤ m) :
    Crosscap M k ∨ Handle M k ∨ Nested M q := by
  have positive : 1 ≤ 2*k*q := Nat.mul_pos (show 0 < 2*k by omega) hq
  let l := (k-1)*(2*k*q-1)+1
  have big : (k-1)*(l-1) < m := large
  rcases A.left.ordered_subrow hm hk (show 1 ≤ l by unfold l; omega) big with
      cap | ⟨f,inc,rev⟩
  · exact .inl cap
  let B := A.select f inc
  rcases B.right.ordered_subrow hm hk positive (show (k-1)*(2*k*q-1) < l from Nat.lt_succ_self _) with
      cap | ⟨g,mono,down⟩
  · exact .inl cap
  exact .inr ((B.select g mono).handle_or_nested hm
    (fun _ _ ij => rev (mono ij)) down hk le_rfl)

end CrossPairs

theorem Nested.mono (h : Nested M q) (sub : M ⊆ N) : Nested N q := by
  obtain ⟨o,A,ord⟩ := h
  exact ⟨o,⟨A.a,A.b,A.c,A.d,fun i => sub (A.ac i),fun i => sub (A.bd i),
    A.ab,A.cd,A.gap,A.banks⟩,ord⟩

#print axioms Row.ordered_subrow
#print axioms CrossPairs.handle_of_overlap
#print axioms CrossPairs.handle_or_nested
#print axioms CrossPairs.extract

end GNRS.Bend
