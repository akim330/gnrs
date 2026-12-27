import Proofs.Combinatorics.GNRSBendES
import Proofs.Combinatorics.GNRSGridRouteBand

/-!
# Contracting intervals of an annulus

A system of concentric cycles and radial paths is represented by its
grid of connected cells. Contacts between consecutive cells, including
across the starting cut, are actual graph edges. A chord at the inner
boundary may be a subdivided path, in which case its interior has first
been absorbed into one endpoint cell. Each side of a nested pattern
can be read in either order.
-/

namespace GNRS.Bend
open SimpleGraph Grid.Route

variable {V : Type*} {G : SimpleGraph V} {n p q : ℕ} {M : Family n}
  {o x y : Fin n} {f : Bool} {i j r s t : ℕ}

/-- An annular grid in the branch-set convention, with row 0 on the
inside and a contact for each specified chord of the inner rim. -/
structure Annulus (G : SimpleGraph V) (M : Family n) (p : ℕ) where
  cell : Fin n → ℕ → Set V
  conn : ∀ x, ∀ ⦃r⦄, r ≤ 2*p → (G.induce (cell x r)).Connected
  dis : ∀ ⦃x y r s⦄, r ≤ 2*p → s ≤ 2*p → x ≠ y ∨ r ≠ s →
    Disjoint (cell x r) (cell y s)
  horiz : ∀ ⦃o x y r⦄, r ≤ 2*p → clock o x + 1 = clock o y →
    Touch G (cell x r) (cell y r)
  vert : ∀ x, ∀ ⦃r⦄, r < 2*p → Touch G (cell x r) (cell x (r+1))
  chord : ∀ ⦃x y⦄, ({x,y} : Chord n) ∈ M → Touch G (cell x 0) (cell y 0)

/-- Increasing coordinates in the specified direction. -/
def coord (o : Fin n) (f : Bool) (x : Fin n) :=
  if f then clock o x else 2*n-clock o x

private theorem below (o x : Fin n) : clock o x < 2*n := by
  unfold clock
  split <;> omega

theorem coord_injective (o : Fin n) (f : Bool) : Function.Injective (coord o f) := by
  intro x y eq
  apply clock_injective o
  have hx := below o x
  have hy := below o y
  unfold coord at eq
  split at eq <;> omega

theorem coord_false_lt : coord o false x < coord o false y ↔ clock o y < clock o x := by
  have hx := below o x
  have hy := below o y
  simp only [coord,Bool.false_eq_true,↓reduceIte]
  omega

private theorem place (lo : clock o x ≤ t) (hi : t ≤ clock o y) :
    ∃ z, clock o z = t := by
  have lb : o.val ≤ t := by unfold clock at lo; split at lo <;> omega
  have ub : t < n + o.val := by unfold clock at hi; split at hi <;> omega
  by_cases h : t < n
  · refine ⟨⟨t,h⟩,?_⟩
    exact ite_eq_left (show o ≤ (⟨t,h⟩ : Fin n) from lb)
  let z : Fin n := ⟨t-n,by omega⟩
  have lt : z < o := show t-n < o.val by omega
  refine ⟨z,?_⟩
  rw [clock,ite_eq_right lt.not_ge]
  change n+(t-n) = t
  omega

private theorem realize (lo : coord o f x ≤ t) (hi : t ≤ coord o f y) :
    ∃ z, coord o f z = t := by
  cases f
  · have hx := below o x
    have hy := below o y
    simp only [coord,Bool.false_eq_true,↓reduceIte] at *
    obtain ⟨z,hz⟩ := place (o := o) (x := y) (y := x) (t := 2*n-t) (by omega) (by omega)
    exact ⟨z,by omega⟩
  exact place lo hi

/-- A list of 2q distinct marks in increasing oriented coordinates.
The function may have arbitrary values after the end of the list. -/
structure Bank (o : Fin n) (f : Bool) (q : ℕ) where
  mark : ℕ → Fin n
  inc : ∀ ⦃i j⦄, i < j → j < 2*q → coord o f (mark i) < coord o f (mark j)

namespace Bank

variable (X : Bank o f q)

/-- Assign each unused position up to the next mark to the current
mark. At the end of the bank, stop immediately at the final mark. -/
def stop (i : ℕ) :=
  if i+1 < 2*q then coord o f (X.mark (i+1))-1 else coord o f (X.mark i)

theorem lo (i) : coord o f (X.mark i) ≤ X.stop i := by
  unfold stop
  split
  next h => have := X.inc (show i < i+1 from Nat.lt_succ_self _) h; omega
  exact le_rfl

theorem hi (hi : i < 2*q) : ∃ j < 2*q, X.stop i ≤ coord o f (X.mark j) := by
  unfold stop
  split
  next h => exact ⟨_,h,Nat.sub_le _ _⟩
  exact ⟨_,hi,le_rfl⟩

theorem next (hi : i+1 < 2*q) : X.stop i + 1 = coord o f (X.mark (i+1)) := by
  have := X.inc (show i < i+1 from Nat.lt_succ_self _) hi
  simp only [stop,hi,↓reduceIte]
  omega

theorem before (ij : i < j) (hj : j < 2*q) : X.stop i < coord o f (X.mark j) := by
  have eq := X.next (i := i) (by omega)
  rcases (show i+1 ≤ j from ij).eq_or_lt with rfl | lt
  · omega
  have := X.inc lt hj
  omega

end Bank

namespace Annulus

variable (A : Annulus G M p)

private theorem next (hr : r ≤ 2*p) (xy : coord o f x + 1 = coord o f y) :
    Touch G (A.cell x r) (A.cell y r) := by
  cases f
  · have hx := below o x
    have hy := below o y
    simp only [coord,Bool.false_eq_true,↓reduceIte] at xy
    exact (A.horiz (o := o) (x := y) (y := x) hr (by omega)).symm
  exact A.horiz hr xy

/-- Every nonempty horizontal interval between two marks is connected. -/
private theorem segment (hr : r ≤ 2*p) (lo : coord o f x ≤ t) (hi : t ≤ coord o f y) :
    (G.induce {v | ∃ z, coord o f x ≤ coord o f z ∧ coord o f z ≤ t ∧
      v ∈ A.cell z r}).Connected := by
  induction t, lo using Nat.le_induction with
  | base =>
    have eq : {v | ∃ z, coord o f x ≤ coord o f z ∧ coord o f z ≤ coord o f x ∧
        v ∈ A.cell z r} = A.cell x r := by
      ext v
      exact ⟨fun ⟨_,a,b,h⟩ => (coord_injective o f (le_antisymm b a)) ▸ h,
        fun h => ⟨x,le_rfl,le_rfl,h⟩⟩
    rw [eq]
    exact A.conn x hr
  | succ t lo ih =>
    let U := {v | ∃ z, coord o f x ≤ coord o f z ∧ coord o f z ≤ t ∧ v ∈ A.cell z r}
    obtain ⟨u,hu⟩ := realize lo (le_trans (Nat.le_succ t) hi)
    obtain ⟨z,hz⟩ := realize (lo.trans (Nat.le_succ t)) hi
    have eq : {v | ∃ a, coord o f x ≤ coord o f a ∧ coord o f a ≤ t+1 ∧
        v ∈ A.cell a r} = U ∪ A.cell z r := by
      ext v
      constructor
      · rintro ⟨a,l,h,mem⟩
        rcases h.eq_or_lt with e | lt
        · exact .inr (coord_injective o f (e.trans hz.symm) ▸ mem)
        exact .inl ⟨a,l,Nat.le_of_lt_succ lt,mem⟩
      rintro (⟨a,l,h,mem⟩ | mem)
      · exact ⟨a,l,by omega,mem⟩
      exact ⟨z,by omega,by omega,mem⟩
    rw [eq]
    obtain ⟨v,hv,a,ha,e⟩ := A.next (o := o) (f := f) (x := u) (y := z) hr (by omega)
    have mem : v ∈ U := ⟨u,by omega,by omega,hv⟩
    exact connected_induce_union (ih (by omega)).preconnected (A.conn z hr).preconnected mem ha e

/-- Contract the unused interval following a mark into its column. -/
def strip (X : Bank o f q) (i r : ℕ) :=
  {v | ∃ z, coord o f (X.mark i) ≤ coord o f z ∧ coord o f z ≤ X.stop i ∧ v ∈ A.cell z r}

theorem sub (X : Bank o f q) (i r) : A.cell (X.mark i) r ⊆ A.strip X i r :=
  fun _ h => ⟨_,le_rfl,X.lo _,h⟩

theorem strip_conn (X : Bank o f q) (hi : i < 2*q) (hr : r ≤ 2*p) :
    (G.induce (A.strip X i r)).Connected := by
  obtain ⟨_,_,h⟩ := X.hi hi
  exact A.segment hr (X.lo i) h

theorem strip_horiz (X : Bank o f q) (hi : i+1 < 2*q) (hr : r ≤ 2*p) :
    Touch G (A.strip X i r) (A.strip X (i+1) r) := by
  have e := X.next hi
  obtain ⟨z,hz⟩ := realize (X.lo i) (show X.stop i ≤ coord o f (X.mark (i+1)) by omega)
  exact (A.next (o := o) (f := f) (x := z) (y := X.mark (i+1)) hr (by omega)).mono
    (fun _ h => ⟨z,hz ▸ X.lo i,hz.le,h⟩) (A.sub X _ _)

theorem strip_vert (X : Bank o f q) (i) (hr : r < 2*p) :
    Touch G (A.strip X i r) (A.strip X i (r+1)) :=
  (A.vert (X.mark i) hr).mono (A.sub X _ _) (A.sub X _ _)

theorem strip_dis (X : Bank o f q) (hi : i < 2*q) (hj : j < 2*q)
    (hr : r ≤ 2*p) (hs : s ≤ 2*p) (ne : i ≠ j ∨ r ≠ s) :
    Disjoint (A.strip X i r) (A.strip X j s) := by
  apply Set.disjoint_left.mpr
  rintro v ⟨x,a,b,h⟩ ⟨y,c,d,k⟩
  apply Set.disjoint_left.mp (A.dis hr hs ?_) h k
  by_cases eq : x = y
  · subst y
    right
    rcases lt_trichotomy i j with ij | e | ji
    · have := X.before ij hj
      omega
    · exact ne.resolve_left (not_not.mpr e)
    have := X.before ji hi
    omega
  exact .inl eq

/-- Two banks separated in clockwise order give disjoint strips,
regardless of the directions chosen for reading the individual banks. -/
theorem strip_separate {g : Bool} (X : Bank o f q) (Y : Bank o g q)
    (sep : ∀ a b, a < 2*q → b < 2*q → clock o (X.mark a) < clock o (Y.mark b))
    (hi : i < 2*q) (hj : j < 2*q) (hr : r ≤ 2*p) (hs : s ≤ 2*p) :
    Disjoint (A.strip X i r) (A.strip Y j s) := by
  apply Set.disjoint_left.mpr
  rintro v ⟨x,a,b,h⟩ ⟨y,c,d,k⟩
  obtain ⟨u,hu,eu⟩ := X.hi hi
  obtain ⟨t,ht,et⟩ := Y.hi hj
  have left : ∃ u < 2*q, clock o x ≤ clock o (X.mark u) := by
    cases f
    · exact ⟨i,hi,le_of_not_gt (fun e => a.not_gt (coord_false_lt.mpr e))⟩
    exact ⟨u,hu,b.trans eu⟩
  have right : ∃ t < 2*q, clock o (Y.mark t) ≤ clock o y := by
    cases g
    · exact ⟨t,ht,le_of_not_gt (fun e => (d.trans et).not_gt (coord_false_lt.mpr e))⟩
    exact ⟨j,hj,c⟩
  obtain ⟨l,hl,al⟩ := left
  obtain ⟨m,hm,bm⟩ := right
  have xy := lt_of_le_of_lt al (lt_of_lt_of_le (sep l m hl hm) bm)
  exact Set.disjoint_left.mp (A.dis hr hs (.inl (fun e => xy.ne (congrArg (clock o) e)))) h k

#print axioms strip_conn
#print axioms strip_dis
#print axioms strip_horiz
#print axioms strip_separate

end Annulus
end GNRS.Bend
