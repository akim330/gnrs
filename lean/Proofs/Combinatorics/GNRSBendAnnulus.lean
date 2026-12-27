import Proofs.Combinatorics.GNRSBendBank
import Proofs.Combinatorics.GNRSBendNested
import Proofs.Combinatorics.GNRSBendPairGrid

/-!
# Nested crosses on an annulus force a clique minor

Read the two banks in opposite directions for nested crosses and in
the same direction for twisted nested crosses. In both cases, a pair
of successive positions on the first bank is matched to the opposite
pair on the second in reverse order. After contracting the unused rim
intervals we obtain two grids with a matching of adjacent crossed pairs.
-/

namespace GNRS.Bend
open SimpleGraph Grid.Route

variable {V : Type*} {G : SimpleGraph V} {n p q : ℕ} {M : Family n}
  {o : Fin n} {f : Bool} {i j r s : ℕ}

/-- Successive positions on one bank. -/
private def interleave (o : Fin n) (a b : Fin q → Fin n) (i : ℕ) :=
  if h : i/2 < q then
    if i%2 = 0 then a ⟨i/2,h⟩ else b ⟨i/2,h⟩
  else o

private theorem even (o : Fin n) (a b : Fin q → Fin n) (hi : i < q) :
    interleave o a b (2*i) = a ⟨i,hi⟩ := by
  simp [interleave,hi]

private theorem odd (o : Fin n) (a b : Fin q → Fin n) (hi : i < q) :
    interleave o a b (2*i+1) = b ⟨i,hi⟩ := by
  have eq : (2*i+1)/2 = i := by omega
  simp [interleave,eq,hi]

private def paired (a b : Fin q → Fin n)
    (ab : ∀ i, coord o f (a i) < coord o f (b i))
    (gap : ∀ ⦃i j⦄, i < j → coord o f (b i) < coord o f (a j)) : Bank o f q where
  mark := interleave o a b
  inc i j ij hj := by
    let u : Fin q := ⟨i/2,by omega⟩
    let v : Fin q := ⟨j/2,by omega⟩
    have left : interleave o a b i = if i%2 = 0 then a u else b u := by
      simp only [interleave,u,dite_eq_left (show i/2 < q by omega)]
    have right : interleave o a b j = if j%2 = 0 then a v else b v := by
      simp only [interleave,v,dite_eq_left (show j/2 < q by omega)]
    rw [left,right]
    by_cases e : i/2 = j/2
    · have uv : u = v := Fin.ext e
      rw [uv,ite_eq_left (show i%2 = 0 by omega),ite_eq_right (show j%2 ≠ 0 by omega)]
      exact ab v
    have uv : u < v := show i/2 < j/2 by omega
    have h := gap uv
    have hl := ab u
    have hr := ab v
    split_ifs <;> omega

/-- False reads the second bank backwards, giving nested crosses.
True reads it forwards, giving the twisted version. -/
structure Seam (M : Family n) (o : Fin n) (f : Bool) (q : ℕ) where
  top : Bank o true q
  bot : Bank o f q
  sep : ∀ i j, i < 2*q → j < 2*q → clock o (top.mark i) < clock o (bot.mark j)
  down : ∀ ⦃i⦄, i < q → ({top.mark (2*i),bot.mark (2*i+1)} : Chord n) ∈ M
  up : ∀ ⦃i⦄, i < q → ({bot.mark (2*i),top.mark (2*i+1)} : Chord n) ∈ M

/-- Standard nested crosses have the required interleaved bank order. -/
theorem Nested.seam (h : Nested M q) : ∃ o, Nonempty (Seam M o false q) := by
  obtain ⟨o,A,rev⟩ := h
  let X : Bank o true q := paired A.a A.b A.ab A.gap
  let Y : Bank o false q := paired A.d A.c (fun i => coord_false_lt.mpr (A.cd i))
    (fun i j ij => coord_false_lt.mpr (rev i j ij))
  refine ⟨o,⟨⟨X,Y,?_,?_,?_⟩⟩⟩
  · intro i j hi hj
    change clock o (interleave o A.a A.b i) < clock o (interleave o A.d A.c j)
    have u : i/2 < q := by omega
    have v : j/2 < q := by omega
    have a := A.ab ⟨i/2,u⟩
    have b := A.banks ⟨i/2,u⟩ ⟨j/2,v⟩
    have c := A.cd ⟨j/2,v⟩
    simp only [interleave,dite_eq_left u,dite_eq_left v]
    split_ifs <;> omega
  · intro i hi
    change ({interleave o A.a A.b (2*i),interleave o A.d A.c (2*i+1)} : Chord n) ∈ M
    rw [even _ _ _ hi,odd _ _ _ hi]
    exact A.ac _
  intro i hi
  change ({interleave o A.d A.c (2*i),interleave o A.a A.b (2*i+1)} : Chord n) ∈ M
  rw [even _ _ _ hi,odd _ _ _ hi,Finset.pair_comm]
  exact A.bd _

namespace Annulus

variable (A : Annulus G M p) (S : Seam M o f q)

/-- The two copies of the radial grid run in opposite directions
vertically. Both copies have the inner boundary at the central seam. -/
def stack (i r : ℕ) :=
  if r ≤ 2*p then A.strip S.top i (2*p-r) else A.strip S.bot i (r-(2*p+1))

theorem upper (i) (hr : r ≤ 2*p) : A.stack S i r = A.strip S.top i (2*p-r) :=
  ite_eq_left hr

theorem lower (i) (hr : 2*p < r) : A.stack S i r = A.strip S.bot i (r-(2*p+1)) :=
  ite_eq_right hr.not_ge

/-- All contacts are inherited from the original annulus. Extra
chords or other host edges can simply be ignored. -/
def pairGrid : PairGrid G p q where
  cell := A.stack S
  conn i r hi hr := by
    by_cases h : r ≤ 2*p
    · rw [A.upper S i h]
      exact A.strip_conn _ hi (by omega)
    rw [A.lower S i (lt_of_not_ge h)]
    exact A.strip_conn _ hi (by omega)
  dis i j r s hi hj hr hs ne := by
    unfold stack
    split_ifs
    · exact A.strip_dis _ hi hj (by omega) (by omega) (by omega)
    · exact A.strip_separate _ _ S.sep hi hj (by omega) (by omega)
    · exact (A.strip_separate _ _ S.sep hj hi (by omega) (by omega)).symm
    exact A.strip_dis _ hi hj (by omega) (by omega) (by omega)
  horiz i r hi hr := by
    unfold stack
    split <;> exact A.strip_horiz _ hi (by omega)
  vert i r hi hr ne := by
    by_cases above : r < 2*p
    · rw [A.upper S i above.le,A.upper S i above,
        show 2*p-r = 2*p-(r+1)+1 by omega]
      exact (A.strip_vert S.top i (by omega)).symm
    rw [A.lower S i (by omega),A.lower S i (by omega),
      show r+1-(2*p+1) = r-(2*p+1)+1 by omega]
    exact A.strip_vert _ i (by omega)
  down i hi := by
    rw [A.upper S _ le_rfl,A.lower S _ (by omega),Nat.sub_self,Nat.sub_self]
    exact (A.chord (S.down hi)).mono (A.sub _ _ _) (A.sub _ _ _)
  up i hi := by
    rw [A.lower S _ (by omega),A.upper S _ le_rfl,Nat.sub_self,Nat.sub_self]
    exact (A.chord (S.up hi)).mono (A.sub _ _ _) (A.sub _ _ _)

include A S in
/-- Both nested and twisted nested crosses force a clique minor,
without an appeal to a flat wall theorem. -/
theorem seam_clique (wide : PairGrid.needed p ≤ q) :
    Problem.Minor (completeGraph (Fin p)) G :=
  (A.pairGrid S).clique wide

include A in
theorem nested_clique (nested : Nested M q) (wide : PairGrid.needed p ≤ q) :
    Problem.Minor (completeGraph (Fin p)) G := by
  obtain ⟨_,⟨s⟩⟩ := nested.seam
  exact A.seam_clique s wide

#print axioms Nested.seam
#print axioms pairGrid
#print axioms seam_clique
#print axioms nested_clique

end Annulus
end GNRS.Bend
