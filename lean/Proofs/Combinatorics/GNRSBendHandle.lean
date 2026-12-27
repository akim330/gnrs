import Proofs.Combinatorics.GNRSBendES

/-!
# From opposite arcs of a planar row to a handle

These are the pure circular-order steps used in KTW, Main Lemma,
Steps 5 and 10. Keeping actual marked points on both sides of a row
allows the next set of paths to be chosen using the same rim. The outer
arc is allowed to run across the original starting cut.
-/

namespace GNRS.Bend

variable {n k l m : ℕ} {M N : Family n} {o a b x : Fin n}

theorem clock_min (o x : Fin n) : clock o o ≤ clock o x := by
  unfold clock
  split_ifs <;> omega

theorem clock_lt_of_between (h : Between o a b) : clock o a < clock o b := by
  have ha := clock_min o a
  have hb := clock_min o b
  rw [between_clock o] at h
  omega

/-- A change of starting cut that passes neither endpoint preserves order. -/
theorem clock_rotate (oa : clock o x ≤ clock o a) (ab : clock o a < clock o b) :
    clock x a < clock x b := by
  rcases oa.eq_or_lt with eq | lt
  · have e := clock_injective o eq
    subst a
    have ne : x ≠ b := fun e => ab.ne (congrArg (clock o) e)
    exact (clock_min x b).lt_of_ne ((clock_injective x).ne ne)
  exact clock_lt_of_between ((between_clock o).mpr (.inl ⟨lt,ab⟩))

theorem Crosscap.mono (h : Crosscap M k) (sub : M ⊆ N) : Crosscap N k := by
  obtain ⟨o,A,up⟩ := h
  exact ⟨o,A.enlarge sub,up⟩

theorem Handle.mono (h : Handle M k) (sub : M ⊆ N) : Handle N k := by
  obtain ⟨o,A,B,ha,hb,xx,xy,yy⟩ := h
  exact ⟨o,A.enlarge sub,B.enlarge sub,ha,hb,xx,xy,yy⟩

namespace Row

variable (A : Row M o k)

/-- The open arc on the inside of every displayed chord. -/
def Core (z : Fin n) : Prop := ∀ i, Between (A.x i) z (A.y i)

/-- The open arc on the outside of every displayed chord. -/
def Rim (z : Fin n) : Prop := ∀ i, Between (A.y i) z (A.x i)

theorem core_not_marked (inside : A.Core x) : ¬ Marked A.family x := by
  rintro ⟨p,hp,hx⟩
  obtain ⟨i,rfl⟩ := A.mem_family.mp hp
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx
  exact hx.elim (inside i).distinct.1.symm (inside i).distinct.2.1

theorem rim_not_marked (outside : A.Rim x) : ¬ Marked A.family x := by
  rintro ⟨p,hp,hx⟩
  obtain ⟨i,rfl⟩ := A.mem_family.mp hp
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx
  exact hx.elim (outside i).distinct.2.1 (outside i).distinct.1.symm

theorem core_not_rim (hk : 1 ≤ k) (inside : A.Core x) : ¬ A.Rim x :=
  fun outside => (inside ⟨0,hk⟩).exclude (outside ⟨0,hk⟩)

/-- Start the reading of the rim at the first endpoint of the row. -/
def start (hk : 1 ≤ k) := A.x ⟨0,hk⟩

theorem start_le (hk : 1 ≤ k) (i : Fin k) :
    clock o (A.start hk) ≤ clock o (A.x i) :=
  A.first.monotone (show (⟨0,hk⟩ : Fin k) ≤ i from Nat.zero_le _)

/-- Start at the first endpoint and discard all undisplayed chords. -/
def rebase (hk : 1 ≤ k) : Row A.family (A.start hk) k where
  x := A.x
  y := A.y
  chord i := A.mem_family.mpr ⟨i,rfl⟩
  first i _ ij := clock_rotate (A.start_le hk i) (A.first ij)
  apart i j := clock_rotate (A.start_le hk i) (A.apart i j)

theorem rebase_down (down : A.Down) (hk : 1 ≤ k) : (A.rebase hk).Down := by
  intro i j ij
  exact clock_rotate (A.apart ⟨0,hk⟩ j).le (down ij)

/-- After the change of cut all of the outer arc follows the row. -/
theorem rim_late (down : A.Down) (hk : 1 ≤ k) (outside : A.Rim x) (i : Fin k) :
    clock (A.start hk) (A.y i) < clock (A.start hk) x := by
  have hi : (⟨0,hk⟩ : Fin k) ≤ i := Nat.zero_le _
  exact lt_of_le_of_lt ((A.rebase_down down hk).antitone hi)
    (clock_lt_of_between (outside ⟨0,hk⟩).rotate.rotate)

/-- If many new chords span the two opposite arcs, either they contain
a crosscap or a reversed subrow of them pairs with the original row to
give a handle. Only the displayed chords of M are needed. -/
theorem crosscap_or_handle (down : A.Down) (hm : Matching N)
    (link : Straddles N A.Core A.Rim) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (large : (l-1)*(k-1) < N.card) :
    Crosscap N l ∨ Handle (A.family ∪ N) k := by
  have inner (x) (hx : A.Core x) (i) :
      clock (A.start hk) (A.x i) < clock (A.start hk) x ∧
      clock (A.start hk) x < clock (A.start hk) (A.y i) :=
    (between_clock_of_lt ((A.rebase hk).apart i i)).mp (hx i)
  have order : ∀ x y, A.Core x → A.Rim y → clock (A.start hk) x < clock (A.start hk) y :=
    fun x _ hx hy => (inner x hx ⟨0,hk⟩).2.trans (A.rim_late down hk hy _)
  rcases ordered_es hm order link hl hk large with ⟨B,up,_⟩ | ⟨B,rev,whereB⟩
  · exact .inl ⟨_,B,up⟩
  exact .inr ⟨A.start hk,(A.rebase hk).enlarge Finset.subset_union_left,
    B.enlarge Finset.subset_union_right,A.rebase_down down hk,rev,
    fun i j => (inner _ (whereB j).1 i).1,fun i j => (inner _ (whereB i).1 j).2,
    fun i j => A.rim_late down hk (whereB j).2 i⟩

/-- Every earlier member of a reversed row lies outside every later
member, including when its second endpoint lies beyond the cut. -/
theorem outside (down : A.Down) {i j : Fin k} (ij : i < j) (a : Fin n)
    (ha : a ∈ ({A.x i,A.y i} : Chord n)) :
    Between (A.y j) a (A.x j) := by
  rw [between_clock o]
  simp only [Finset.mem_insert,Finset.mem_singleton] at ha
  rcases ha with rfl | rfl
  · exact .inr (.inl ⟨A.first ij,A.apart j j⟩)
  exact .inr (.inr ⟨A.apart j j,down ij⟩)

end Row

/-- At least m distinct marked positions lie in the specified region. -/
def Reserved (M : Family n) (P : Fin n → Prop) (m : ℕ) : Prop :=
  ∃ f : Fin m → Fin n, Function.Injective f ∧ ∀ i, Marked M (f i) ∧ P (f i)

namespace Row

variable (A : Row M o k)

/-- A block of at least ⌈m/2⌉ chords contributes m distinct endpoints.
Use the parity of the position to read each successive pair of endpoints. -/
private theorem reserve (down : A.Down) (P : Fin n → Prop)
    (j : ℕ) (fits : j + (m+1)/2 ≤ k)
    (block : ∀ i : Fin k, j ≤ i.val → i.val < j + (m+1)/2 →
      ∀ a ∈ ({A.x i,A.y i} : Chord n), P a) : Reserved M P m := by
  let slot (i : Fin m) : Fin k := ⟨j+i.val/2,by omega⟩
  let f (i : Fin m) := if i.val % 2 = 0 then A.x (slot i) else A.y (slot i)
  have member (i : Fin m) : f i ∈ ({A.x (slot i),A.y (slot i)} : Chord n) := by
    unfold f
    split <;> simp
  have pos (i : Fin m) : (slot i).val = j+i.val/2 := rfl
  refine ⟨f,?_,fun i => ⟨⟨_,A.chord _,member i⟩,block _ ?_ ?_ _ (member i)⟩⟩
  · intro i h eq
    have pi := pos i
    have ph := pos h
    unfold f at eq
    split_ifs at eq
    · have e : slot i = slot h := A.first.injective (congrArg (clock o) eq)
      omega
    · exact (A.distinct _ _ eq).elim
    · exact (A.distinct _ _ eq.symm).elim
    have e : slot i = slot h := (show StrictAnti (clock o ∘ A.y) from down).injective
      (congrArg (clock o) eq)
    omega
  · rw [pos]; omega
  · rw [pos]; omega

/-- Take exactly m consecutive chords, leaving enough on each side to
supply l unused marks. Dropping any excess chords at the end avoids
a rounding issue when the original size is 2m+2 and l = m. -/
theorem middle (down : A.Down) (space : (l+1)/2 + m + (l+1)/2 ≤ k) :
    ∃ B : Row M o m, B.Down ∧ B.family ⊆ A.family ∧
      Reserved M B.Core l ∧ Reserved M B.Rim l := by
  let f (i : Fin m) : Fin k := ⟨(l+1)/2+i.val,by omega⟩
  have pos (i : Fin m) : (f i).val = (l+1)/2+i.val := rfl
  have inc : StrictMono f := by
    intro i j ij
    exact (show (f i).val < (f j).val by rw [pos,pos]; omega)
  let B := A.select f inc
  refine ⟨B,fun _ _ ij => down (inc ij),?_,?_,?_⟩
  · intro p hp
    obtain ⟨i,rfl⟩ := B.mem_family.mp hp
    exact A.mem_family.mpr ⟨f i,rfl⟩
  · apply A.reserve down B.Core ((l+1)/2+m) space
    intro j hj _ a ha i
    have h : f i < j := by have := pos i; omega
    exact (A.inside_iff down _ _ a ha).mpr h
  apply A.reserve down B.Rim 0 (by omega)
  intro j _ hj a ha i
  have h : j < f i := by have := pos i; omega
  exact A.outside down h _ ha

end Row

/-- Ordered extraction with unused marks on both sides. A qualitative
application may enlarge the input bound to this Erdős–Szekeres threshold
and does not need the additional alternatives of KTW strongES. -/
theorem Transaction.buffered (h : Transaction M) (hm : Matching M)
    (hk : 1 ≤ k) (large : (k-1)*(2*m+1) < M.card) :
    Crosscap M k ∨ ∃ o, ∃ B : Row M o m,
      B.Down ∧ Reserved M B.Core m ∧ Reserved M B.Rim m := by
  rcases h.es hm hk (show 1 ≤ 2*m+2 by omega) large with cap | ⟨o,A,down⟩
  · exact .inl cap
  obtain ⟨B,d,_,inside,outside⟩ := A.middle (m := m) (l := m) down (by omega)
  exact .inr ⟨o,B,d,inside,outside⟩

#print axioms Row.crosscap_or_handle
#print axioms Row.middle
#print axioms Transaction.buffered

end GNRS.Bend
