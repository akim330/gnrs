import Proofs.Combinatorics.GNRSBendPlanar
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Find

/-!
# Ordered subtransactions at the Erdős–Szekeres threshold

This is the finite endpoint version of KTW, `secES.tex`, `transES`.
We use the elementary two-rank proof of the finite Erdős–Szekeres
theorem. The infinitary Mathlib result
`exists_increasing_or_nonincreasing_subseq` by itself would not give
the required finite bound. The witnesses below are the original chords
and give the actual order along each bank.
-/

namespace GNRS.Bend

section Selection

variable {α : Type*} {k : ℕ} {R : α → α → Prop} {x y : α}

/-- The chain of length `k` lies strictly after a specified member. -/
private def After (R : α → α → Prop) (x : α) (k : ℕ) : Prop :=
  ∃ f : Fin k → α, (∀ i j, i < j → R (f i) (f j)) ∧ ∀ i, R x (f i)

/-- Add the specified member at the front of its chain. -/
private theorem prepend {f : Fin k → α} (tail : ∀ i j, i < j → R (f i) (f j))
    (head : ∀ i, R x (f i)) :
    ∀ i j : Fin (k+1), i < j → R (Fin.cons (α := fun _ => α) x f i) (Fin.cons (α := fun _ => α) x f j) := by
  intro i j ij
  cases j using Fin.cases with
  | zero => exact (Fin.not_lt_zero i ij).elim
  | succ j =>
    cases i using Fin.cases with
    | zero => simpa only [Fin.cons_zero,Fin.cons_succ] using head j
    | succ i => simpa only [Fin.cons_succ] using tail i j (Fin.succ_lt_succ_iff.mp ij)

/-- With no chain of length `k+1`, assign the maximum length after x
as its rank. The least missing length makes the empty domain harmless. -/
private theorem ranks (trans : ∀ x y z, R x y → R y z → R x z)
    (avoid : ¬∃ f : Fin (k+1) → α, ∀ i j, i < j → R (f i) (f j)) :
    ∃ c : α → Fin k, ∀ x y, R x y → c x ≠ c y := by
  classical
  have cap (x : α) : ¬ After R x k := by
    rintro ⟨f,tail,head⟩
    exact avoid ⟨Fin.cons (α := fun _ => α) x f,prepend tail head⟩
  have fails (x : α) : ∃ l, ¬ After R x l := ⟨k,cap x⟩
  let first (x : α) := Nat.find (fails x)
  have missing (x : α) : ¬ After R x (first x) := Nat.find_spec (fails x)
  have pos (x : α) : 0 < first x := by
    by_contra no
    have e : first x = 0 := by omega
    have bad := missing x
    rw [e] at bad
    exact bad ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  let c (x : α) : Fin k := ⟨first x - 1,by
    have up : first x ≤ k := Nat.find_min' (fails x) (cap x)
    have below := pos x
    omega⟩
  refine ⟨c,?_⟩
  intro x y xy equal
  have cy : (c y).val < first y := by
    have hy := pos y
    simp only [c]
    omega
  have size : (c y).val + 1 = first x := by
    rw [← equal]
    have hx := pos x
    simp only [c]
    omega
  have yes : After R y (c y).val := by
    by_contra no
    exact Nat.find_min (fails y) cy no
  obtain ⟨f,tail,head⟩ := yes
  apply missing x
  rw [← size]
  refine ⟨Fin.cons (α := fun _ => α) y f,prepend tail head,?_⟩
  intro i
  cases i using Fin.cases with
  | zero => simpa only [Fin.cons_zero] using xy
  | succ i => simpa only [Fin.cons_succ] using trans x y _ xy (head i)

/-- Finite Erdős–Szekeres for two injective lists of coordinates.
An element is determined by its increasing and decreasing ranks. -/
theorem finite_es [Fintype α] (x y : α → ℕ) (ix : Function.Injective x)
    (iy : Function.Injective y) {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t)
    (large : (s-1)*(t-1) < Fintype.card α) :
    (∃ f : Fin s → α, StrictMono (x ∘ f) ∧ StrictMono (y ∘ f)) ∨
    (∃ f : Fin t → α, StrictMono (x ∘ f) ∧ StrictAnti (y ∘ f)) := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hs)
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ht)
  simp only [Nat.succ_sub_one] at large
  by_contra bad
  let inc (a b : α) := x a < x b ∧ y a < y b
  let dec (a b : α) := x a < x b ∧ y b < y a
  have noI : ¬∃ f : Fin (s+1) → α, ∀ i j, i < j → inc (f i) (f j) := by
    rintro ⟨f,h⟩
    exact bad (.inl ⟨f,fun i j ij => (h i j ij).1,fun i j ij => (h i j ij).2⟩)
  have noD : ¬∃ f : Fin (t+1) → α, ∀ i j, i < j → dec (f i) (f j) := by
    rintro ⟨f,h⟩
    exact bad (.inr ⟨f,fun i j ij => (h i j ij).1,fun i j ij => (h i j ij).2⟩)
  obtain ⟨a,ca⟩ := ranks (fun _ _ _ i j => ⟨i.1.trans j.1,i.2.trans j.2⟩) noI
  obtain ⟨b,cb⟩ := ranks (fun _ _ _ i j => ⟨i.1.trans j.1,j.2.trans i.2⟩) noD
  let pair (p : α) := (a p,b p)
  have diff : ∀ p q, x p < x q → pair p ≠ pair q := by
    intro p q pq equal
    rcases lt_or_gt_of_ne (iy.ne (fun e => pq.ne (congrArg x e))) with h|h
    · exact ca p q ⟨pq,h⟩ (congrArg Prod.fst equal)
    exact cb p q ⟨pq,h⟩ (congrArg Prod.snd equal)
  have inj : Function.Injective pair := by
    intro p q eq
    rcases lt_trichotomy (x p) (x q) with h|h|h
    · exact (diff _ _ h eq).elim
    · exact ix h
    exact (diff _ _ h eq.symm).elim
  have upper := Fintype.card_le_of_injective pair inj
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at upper
  exact large.not_ge upper

#print axioms finite_es

end Selection

section Rows

variable {n k l : ℕ} {M N : Family n} {o a b s t x y : Fin n}

/-- Read from the cut just before `o`, adding one full turn to
positions passed after the wraparound. -/
def clock (o x : Fin n) : ℕ := if o ≤ x then x.val else n + x.val

theorem clock_injective (o : Fin n) : Function.Injective (clock o) := by
  intro x y eq
  unfold clock at eq
  split_ifs at eq <;> omega

theorem between_clock (o : Fin n) :
    Between a x b ↔
      (clock o a < clock o x ∧ clock o x < clock o b) ∨
      (clock o x < clock o b ∧ clock o b < clock o a) ∨
      (clock o b < clock o a ∧ clock o a < clock o x) := by
  unfold Between clock
  split_ifs <;> omega

theorem split_clock :
    Split s t a b ↔ (clock s a < clock s t ↔ ¬ clock s b < clock s t) := by
  unfold Split Through Between clock
  split_ifs <;> omega

theorem between_clock_of_lt (ab : clock o a < clock o b) :
    Between a x b ↔ clock o a < clock o x ∧ clock o x < clock o b := by
  rw [between_clock o]
  omega

/-- A list of actual members, with their first endpoints increasing
and all second endpoints later on the rim. -/
structure Row (M : Family n) (o : Fin n) (k : ℕ) where
  x : Fin k → Fin n
  y : Fin k → Fin n
  chord : ∀ i, {x i,y i} ∈ M
  first : StrictMono (clock o ∘ x)
  apart : ∀ i j, clock o (x i) < clock o (y j)

namespace Row

variable (A : Row M o k)

/-- The second endpoints occur in the same order, giving a crosscap. -/
def Up : Prop := StrictMono (clock o ∘ A.y)

/-- The second endpoints occur in reverse order, giving a planar row. -/
def Down : Prop := StrictAnti (clock o ∘ A.y)

/-- Both blocks lie in the specified parts of the rim. -/
def Within (P Q : Fin n → Prop) : Prop := ∀ i, P (A.x i) ∧ Q (A.y i)

/-- Retain precisely the given positions with their existing order. -/
def select (f : Fin l → Fin k) (inc : StrictMono f) : Row M o l where
  x i := A.x (f i)
  y i := A.y (f i)
  chord i := A.chord (f i)
  first := A.first.comp inc
  apart i j := A.apart (f i) (f j)

/-- Enlarge the ambient family without changing the endpoints. -/
def enlarge (sub : M ⊆ N) : Row N o k :=
  ⟨A.x,A.y,fun i => sub (A.chord i),A.first,A.apart⟩

/-- The subfamily consisting of the displayed chords. -/
def family : Family n := Finset.univ.image fun i => ({A.x i,A.y i} : Chord n)

theorem mem_family {p : Chord n} : p ∈ A.family ↔ ∃ i, p = {A.x i,A.y i} := by
  simp [family,eq_comm]

theorem sub : A.family ⊆ M := by
  intro p hp
  obtain ⟨i,rfl⟩ := A.mem_family.mp hp
  exact A.chord i

theorem distinct (i j : Fin k) : A.x i ≠ A.y j :=
  fun eq => (A.apart i j).ne (congrArg (clock o) eq)

/-- First and second blocks cannot overlap, and the first endpoints
are strictly increasing, so no chord is counted twice. -/
theorem size : A.family.card = k := by
  have inj : Function.Injective (fun i => ({A.x i,A.y i} : Chord n)) := by
    intro i j eq
    change ({A.x i,A.y i} : Chord n) = {A.x j,A.y j} at eq
    have m : A.x i ∈ ({A.x j,A.y j} : Chord n) := by rw [← eq]; simp
    simp only [Finset.mem_insert,Finset.mem_singleton] at m
    exact A.first.injective (congrArg (clock o) (m.resolve_right (A.distinct i j)))
  rw [family,Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin]

/-- If the second endpoints are decreasing, every other displayed
chord has both ends on the same side of the chosen chord. -/
theorem inside_iff (down : A.Down) (i j : Fin k) (a : Fin n)
    (ha : a ∈ ({A.x j,A.y j} : Chord n)) :
    Between (A.x i) a (A.y i) ↔ i < j := by
  rw [between_clock_of_lt (A.apart i i)]
  simp only [Finset.mem_insert,Finset.mem_singleton] at ha
  rcases ha with rfl | rfl
  · exact (and_iff_left (A.apart j i)).trans A.first.lt_iff_lt
  exact (and_iff_right (A.apart i j)).trans
    (show StrictAnti (clock o ∘ A.y) from down).lt_iff_gt

theorem planar (down : A.Down) : Planar A.family := by
  intro p hp a ha b hb q hq x hx y hy axb bya
  obtain ⟨i,rfl⟩ := A.mem_family.mp hp
  obtain ⟨j,rfl⟩ := A.mem_family.mp hq
  have same := (A.inside_iff down i j x hx).trans (A.inside_iff down i j y hy).symm
  simp only [Finset.mem_insert,Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact axb.distinct.2.2 rfl
  · exact (same.mp axb).exclude bya
  · exact (same.mpr bya).exclude axb
  exact axb.distinct.2.2 rfl

end Row

/-- A crosscap of thickness k exhibited inside M. -/
def Crosscap (M : Family n) (k : ℕ) : Prop :=
  ∃ o, ∃ A : Row M o k, A.Up

/-- Two reversed rows with interleaved blocks, in the order first
block of A, first block of B, second block of A, second block of B.
This is a handle of thickness k in the KTW convention. -/
def Handle (M : Family n) (k : ℕ) : Prop :=
  ∃ o, ∃ A B : Row M o k, A.Down ∧ B.Down ∧
    (∀ i j, clock o (A.x i) < clock o (B.x j)) ∧
    (∀ i j, clock o (B.x i) < clock o (A.y j)) ∧
    (∀ i j, clock o (A.y i) < clock o (B.y j))

end Rows

section Extraction

variable {n k l : ℕ} {M : Family n} {o t : Fin n} {P Q : Fin n → Prop}

/-- Each chord can be oriented from P to Q. -/
def Straddles (M : Family n) (P Q : Fin n → Prop) : Prop :=
  ∀ p ∈ M, ∃ a b, p = {a,b} ∧ P a ∧ Q b

/-- Orient the chords by the two bank cuts. -/
theorem Banks.straddles (h : Banks M o t) (hm : Matching M) :
    Straddles M (fun x => clock o x < clock o t) (fun y => clock o t ≤ clock o y) := by
  intro p hp
  obtain ⟨a,b,ne,rfl⟩ := Finset.card_eq_two.mp (hm.two p hp)
  have diff := split_clock.mp (h _ hp a (by simp) b (by simp) ne)
  by_cases first : clock o a < clock o t
  · exact ⟨a,b,rfl,first,not_lt.mp (diff.mp first)⟩
  exact ⟨b,a,Finset.pair_comm a b,by omega,not_lt.mp first⟩

/-- Extract ordered chords without changing the caller's two blocks.
The blocks may include unused rim points and need not be entire banks. -/
theorem ordered_es (hm : Matching M) (order : ∀ a b, P a → Q b → clock o a < clock o b)
    (link : Straddles M P Q) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (large : (k-1)*(l-1) < M.card) :
    (∃ A : Row M o k, A.Up ∧ A.Within P Q) ∨
    (∃ B : Row M o l, B.Down ∧ B.Within P Q) := by
  classical
  have orient (p : M) : ∃ a b, p.val = {a,b} ∧ P a ∧ Q b := link _ p.property
  choose a b eq left right using orient
  have ma (p : M) : a p ∈ p.val := by rw [eq p]; simp
  have mb (p : M) : b p ∈ p.val := by rw [eq p]; simp
  have ia : Function.Injective (clock o ∘ a) := by
    intro p q h
    have e : a p = a q := clock_injective o h
    exact Subtype.ext (hm.unique p.property q.property (ma p) (e.symm ▸ ma q))
  have ib : Function.Injective (clock o ∘ b) := by
    intro p q h
    have e : b p = b q := clock_injective o h
    exact Subtype.ext (hm.unique p.property q.property (mb p) (e.symm ▸ mb q))
  have member (p : M) : ({a p,b p} : Chord n) ∈ M := (eq p) ▸ p.property
  have sep (p q : M) := order _ _ (left p) (right q)
  have bound : (k-1)*(l-1) < Fintype.card M := by rw [Fintype.card_coe]; exact large
  rcases finite_es _ _ ia ib hk hl bound with ⟨f,inc,up⟩ | ⟨f,inc,down⟩
  · let A : Row M o k :=
      ⟨a ∘ f,b ∘ f,fun i => member (f i),inc,fun i j => sep (f i) (f j)⟩
    exact .inl ⟨A,up,fun i => ⟨left (f i),right (f i)⟩⟩
  let A : Row M o l :=
    ⟨a ∘ f,b ∘ f,fun i => member (f i),inc,fun i j => sep (f i) (f j)⟩
  exact .inr ⟨A,down,fun i => ⟨left (f i),right (f i)⟩⟩

/-- The bank version keeps the starting cut and the cut separating
the two endpoint blocks. -/
theorem Banks.es (h : Banks M o t) (hm : Matching M) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (large : (k-1)*(l-1) < M.card) :
    (∃ A : Row M o k, A.Up ∧ ∀ i, clock o (A.x i) < clock o t ∧ clock o t ≤ clock o (A.y i)) ∨
    (∃ B : Row M o l, B.Down ∧ ∀ i, clock o (B.x i) < clock o t ∧ clock o t ≤ clock o (B.y i)) :=
  ordered_es hm (fun _ _ hx hy => lt_of_lt_of_le hx hy) (h.straddles hm) hk hl large

/-- KTW `transES`, with the ordered planar witness retained. -/
theorem Transaction.es (h : Transaction M) (hm : Matching M) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (large : (k-1)*(l-1) < M.card) :
    Crosscap M k ∨ ∃ o, ∃ A : Row M o l, A.Down := by
  obtain ⟨o,t,cuts⟩ := h
  rcases cuts.es hm hk hl large with ⟨A,up,_⟩ | ⟨A,down,_⟩
  · exact .inl ⟨o,A,up⟩
  exact .inr ⟨o,A,down⟩

/-- A crosscap of order k or a planar transaction of exactly order l. -/
theorem transES (hm : Matching M) (tr : Transaction M) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (large : (k-1)*(l-1)+1 ≤ M.card) :
    Crosscap M k ∨ ∃ N ⊆ M, N.card = l ∧ Matching N ∧ Transaction N ∧ Planar N := by
  rcases tr.es hm hk hl large with cap | ⟨o,A,down⟩
  · exact .inl cap
  exact .inr ⟨A.family,A.sub,A.size,hm.mono A.sub,tr.mono A.sub,A.planar down⟩

#print axioms ordered_es
#print axioms Transaction.es
#print axioms transES

end Extraction
end GNRS.Bend
