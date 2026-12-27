import Proofs.Combinatorics.GNRSBendGrid

/-!
# An adjacent transposition and a prescribed contact

To transpose neighboring branches, shift the entire row to place those
two branches on either side of the diagonals. Close the gap between
them, follow the two diagonal edges, reopen the gap and translate back.
Every previous contact is preserved. The branches being swapped also
become adjacent at the closed gap.
-/

namespace GNRS.Bend.CrossGrid
open SimpleGraph Grid.Route

variable {V : Type*} {G : SimpleGraph V} {p w : ℕ} {A : CrossGrid G p w}
  {c b : ℕ} {B : Fin p → Set V} {π : Equiv.Perm (Fin p)} {i j : Fin p}

/-- Use the free row one step above the designated branch. -/
private def tight (π : Equiv.Perm (Fin p)) (b : ℕ) (j t : Fin p) :=
  if t = j then row π b t - 1 else row π b t

private theorem tight_bound (hb : b ≤ 2*p) (π : Equiv.Perm (Fin p)) (j t) :
    tight π b j t ≤ 4*p+1 := by
  have h := row_bound hb π t
  unfold tight
  split <;> omega

private theorem tight_close (π : Equiv.Perm (Fin p)) (b : ℕ) (j t) :
    tight π b j t ≤ row π b t ∧ row π b t ≤ tight π b j t + 1 := by
  unfold tight
  split <;> omega

/-- Keep each branch in its two private rows during compression. -/
private theorem tight_sep (π : Equiv.Perm (Fin p)) (b : ℕ) (j t u : Fin p) (ne : t ≠ u) :
    row π b t ≠ row π b u ∧ row π b t ≠ tight π b j u ∧
    tight π b j t ≠ row π b u ∧ tight π b j t ≠ tight π b j u := by
  have ht := tight_close π b j t
  have hu := tight_close π b j u
  have neq := π.injective.ne ne
  unfold row at *
  omega

/-- The new position of each branch, interchanging i and j. -/
def exchange (π : Equiv.Perm (Fin p)) (i j : Fin p) : Equiv.Perm (Fin p) :=
  (Equiv.swap i j).trans π

@[simp] theorem exchange_left (π : Equiv.Perm (Fin p)) (i j) :
    exchange π i j i = π j := by simp [exchange]

@[simp] theorem exchange_right (π : Equiv.Perm (Fin p)) (i j) :
    exchange π i j j = π i := by simp [exchange]

theorem exchange_other (π : Equiv.Perm (Fin p)) {t} (hi : t ≠ i) (hj : t ≠ j) :
    exchange π i j t = π t := by simp [exchange,Equiv.swap_apply_of_ne_of_ne hi hj]

/-- Move the lower of the two branches one step closer to the upper. -/
private theorem Front.compress (F : A.Front c (row π b) B) (j : Fin p)
    (hb : b ≤ 2*p) (room : c < w) :
    ∃ C, A.Front (c+1) (tight π b j) C ∧ B ≤ C := by
  refine F.step (r := row π b) room
    (fun t => ⟨row_bound hb π t,tight_bound hb π j t⟩)
    (fun t => A.horiz room (row_bound hb π t)) ?_ (tight_sep π b j)
  intro t
  have := tight_close π b j t
  omega

/-- Use the two diagonals or a straight edge, according to the label. -/
private theorem exchange_edge (A : CrossGrid G p w) (hb : b ≤ 2*p) (room : c < w)
    (top : row π b i = 2*p) (bot : row π b j = 2*p+2) (t) :
    Touch G (A.cell c (tight π b j t)) (A.cell (c+1) (tight (exchange π i j) b i t)) := by
  have ne : i ≠ j := by rintro rfl; omega
  by_cases hi : t = i
  · subst t
    simp only [tight,ne,↓reduceIte,top]
    have e : row (exchange π i j) b i = 2*p+2 := by simpa only [row,exchange_left] using bot
    rw [e]
    exact A.down room
  by_cases hj : t = j
  · subst t
    simp only [tight,hi,↓reduceIte,bot]
    have e : row (exchange π i j) b j = 2*p := by simpa only [row,exchange_right] using top
    rw [e]
    exact A.up room
  have e : row (exchange π i j) b t = row π b t := by rw [row,exchange_other π hi hj,row]
  simp only [tight,hi,hj,↓reduceIte,e]
  exact A.horiz room (row_bound hb π t)

/-- Exchange at the central rows and immediately restore the free
rows on both sides of each occupied position. -/
private theorem Front.cross (F : A.Front c (tight π b j) B) (hb : b ≤ 2*p) (room : c < w)
    (top : row π b i = 2*p) (bot : row π b j = 2*p+2) :
    ∃ C, A.Front (c+1) (row (exchange π i j) b) C ∧ B ≤ C ∧ Touch G (C i) (C j) := by
  let τ := exchange π i j
  have valid (t) : tight τ b i t ≤ 4*p+1 ∧ row τ b t ≤ 4*p+1 :=
    ⟨tight_bound hb τ i t,row_bound hb τ t⟩
  have turn (t) : tight τ b i t ≤ row τ b t + 1 ∧ row τ b t ≤ tight τ b i t + 1 := by
    have := tight_close τ b i t
    omega
  have sep (t u) (ne : t ≠ u) :
      tight τ b i t ≠ tight τ b i u ∧ tight τ b i t ≠ row τ b u ∧
      row τ b t ≠ tight τ b i u ∧ row τ b t ≠ row τ b u := by
    obtain ⟨a,b,c,d⟩ := tight_sep τ b i t u ne
    exact ⟨d,c,b,a⟩
  obtain ⟨C,last,inc⟩ := F.step room valid (exchange_edge A hb room top bot) turn sep
  refine ⟨C,last,inc,?_⟩
  have a := (F.end_cell i).trans (inc i)
  have b := (F.end_cell j).trans (inc j)
  have ne : i ≠ j := by rintro rfl; omega
  simp only [tight,ne,↓reduceIte,top,bot] at a b
  exact (A.vert room.le (show 2*p < 4*p+1 by omega)).mono a b

/-- Maximal number of columns used by any one adjacent transposition. -/
def swapCost (p : ℕ) := 4*p+2

/-- Perform the requested adjacent swap. This operation works for any
current permutation and keeps all previously occupied branch vertices. -/
theorem Front.transpose (F : A.Front c (row π 0) B)
    (adj : (π i).val + 1 = (π j).val) (room : c + swapCost p ≤ w) :
    ∃ d ≤ c + swapCost p, ∃ C, A.Front d (row (exchange π i j) 0) C ∧
      B ≤ C ∧ Touch G (C i) (C j) := by
  let b := 2*p-2*(π i).val
  have hb : b ≤ 2*p := Nat.sub_le _ _
  have top : row π b i = 2*p := by unfold row b; omega
  have bot : row π b j = 2*p+2 := by unfold row b; omega
  unfold swapCost at room ⊢
  obtain ⟨C,f,h,_⟩ := F.raise hb (by omega)
  obtain ⟨D,g,l⟩ := f.compress j hb (by omega)
  obtain ⟨E,s,u,touch⟩ := g.cross hb (by omega) top bot
  obtain ⟨T,last,v⟩ := s.lower hb (by omega)
  exact ⟨_,by omega,T,last,h.trans (l.trans (u.trans v)),touch.mono (v i) (v j)⟩

/-- Budget for bringing an arbitrary pair of branches into contact. -/
def contactCost (p : ℕ) := p * swapCost p

/-- Move the first label toward the second one. A label one step to
the right always exists until the two labels occupy adjacent slots. -/
private theorem Front.right (F : A.Front c (row π 0) B) (lt : π i < π j)
    (n : ℕ) (gap : (π j).val ≤ (π i).val + n) (room : c + n * swapCost p ≤ w) :
    ∃ d ≤ c + n * swapCost p, ∃ τ C, A.Front d (row τ 0) C ∧ B ≤ C ∧ Touch G (C i) (C j) := by
  induction n generalizing π c B with
  | zero => omega
  | succ n ih =>
    rw [Nat.succ_mul] at room ⊢
    by_cases adj : (π i).val + 1 = (π j).val
    · obtain ⟨d,bd,C,last,h⟩ := F.transpose adj (by omega)
      exact ⟨d,by omega,_,C,last,h⟩
    let k := π.symm ⟨(π i).val+1,by omega⟩
    have hk : (π i).val+1 = (π k).val := by simp [k]
    have ji : j ≠ i := by rintro rfl; omega
    have jk : j ≠ k := fun e => adj (hk.trans (congrArg (fun t => (π t).val) e.symm))
    obtain ⟨d,bd,C,next,inc,_⟩ := F.transpose hk (by omega)
    have less : exchange π i k i < exchange π i k j := by
      rw [exchange_left,exchange_other π ji jk]
      omega
    have dist : (exchange π i k j).val ≤ (exchange π i k i).val + n := by
      rw [exchange_left,exchange_other π ji jk]
      omega
    obtain ⟨e,be,τ,D,last,sub,touch⟩ := ih next less dist (by omega)
    exact ⟨e,by omega,τ,D,last,inc.trans sub,touch⟩

/-- Contact between any two distinct labels, irrespective of the
permutation left by earlier operations. -/
theorem Front.contact (F : A.Front c (row π 0) B) (ne : i ≠ j)
    (room : c + contactCost p ≤ w) :
    ∃ d ≤ c + contactCost p, ∃ τ C, A.Front d (row τ 0) C ∧ B ≤ C ∧ Touch G (C i) (C j) := by
  rcases lt_or_gt_of_ne (π.injective.ne ne) with lt | lt
  · exact F.right lt p (by omega) room
  obtain ⟨d,bd,τ,C,last,sub,touch⟩ := F.right lt p (by omega) room
  exact ⟨d,bd,τ,C,last,sub,touch.symm⟩

#print axioms Front.transpose
#print axioms Front.contact

end GNRS.Bend.CrossGrid
