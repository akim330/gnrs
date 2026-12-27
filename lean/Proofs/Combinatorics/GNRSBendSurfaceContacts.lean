import Proofs.Combinatorics.GNRSBendSurfaceFront

/-!
# One contact using two fresh patterns

Let i enter closer to the rim than j. Put i at the rim,
moving only the prefix ending with i, then send the rim row
to the position just before j. Neither move affects j. All
previous contacts survive as the branches are only enlarged.
-/
noncomputable section
open scoped Classical
namespace GNRS.Bend
open SimpleGraph Grid.Route

universe u
variable {V : Type u} {G : SimpleGraph V} {n p k l t q r s i j a b : ℕ}
  {M N : Family n} {o u v x y c d e z : Fin n} {σ τ : ℕ → ℕ}

namespace Surface

variable {A : Annulus G M q} {Z : Fin p → ℕ} {B : Fin p → Set V}

namespace Front

theorem ordered (F : Front A o c Z B) (U : Moves M o c d p) (W : Moves M o d e p)
    (depth : p ≤ 2*q) (i j : Fin p) (h : Z i < Z j) :
    ∃ Z' C, Front A o e Z' C ∧ B ≤ C ∧ Touch G (C i) (C j) := by
  have hj := F.bound j
  obtain ⟨σ,⟨J⟩,hσ⟩ := U.front (Z i+1) (by omega) (by omega)
  obtain ⟨τ,⟨K⟩,hτ⟩ := W.back (Z j) (by omega) hj.le
  obtain ⟨C,E,bc⟩ := F.extend J (by omega) depth
  obtain ⟨D,H,cd⟩ := E.extend K hj.le depth
  refine ⟨_,D,H,bc.trans cd,H.touch depth i j ?_⟩
  have hi : σ (Z i) = 0 := hσ
  dsimp only [Function.comp_apply]
  rw [hi,hτ,J.idle (Z j) h,K.idle (Z j) le_rfl]
  omega

theorem contact (F : Front A o c Z B) (U : Moves M o c d p) (W : Moves M o d e p)
    (depth : p ≤ 2*q) (i j : Fin p) (ne : i ≠ j) :
    ∃ Z' C, Front A o e Z' C ∧ B ≤ C ∧ Touch G (C i) (C j) := by
  rcases (F.inj.ne ne).lt_or_gt with h|h
  · exact F.ordered U W depth i j h
  obtain ⟨Z',C,E,inc,h⟩ := F.ordered U W depth j i h
  exact ⟨Z',C,E,inc,h.symm⟩

end Front

/-- A sequence of usable intervals, each sharing a column
with the preceding one. -/
structure Schedule (M : Family n) (o : Fin n) (t p : ℕ) where
  col : Fin t → Fin n
  next : ∀ i, ∀ h : i+1 < t, Moves M o (col ⟨i,by omega⟩) (col ⟨i+1,h⟩) p

namespace Schedule

variable (L : Schedule M o t p)

/-- Iterate with two intervals per off-diagonal request. -/
theorem contacts (A : Annulus G M q) (depth : p ≤ 2*q)
    (R : Finset (Fin p × Fin p)) (off : ∀ e ∈ R, e.1 ≠ e.2) (room : 2*R.card < t) :
    ∃ Z B, Front A o (L.col ⟨2*R.card,room⟩) Z B ∧ ∀ e ∈ R, Touch G (B e.1) (B e.2) := by
  induction R using Finset.induction_on with
  | empty =>
    obtain ⟨B,F⟩ := Front.start A o (L.col ⟨0,by omega⟩) depth
    exact ⟨_,B,F,fun a h => (Finset.notMem_empty a h).elim⟩
  | @insert a R fresh ih =>
    rw [Finset.card_insert_of_notMem fresh] at room
    obtain ⟨Z,B,F,h⟩ := ih (fun e he => off e (Finset.mem_insert_of_mem he)) (by omega)
    obtain ⟨Z',C,E,inc,touch⟩ := F.contact (L.next (2*R.card) (by omega))
      (L.next (2*R.card+1) (by omega)) depth a.1 a.2 (off a (Finset.mem_insert_self _ _))
    refine ⟨Z',C,?_,?_⟩
    · have eq : (⟨2*(insert a R).card,by rw [Finset.card_insert_of_notMem fresh]; omega⟩ : Fin t) =
          ⟨2*R.card+1+1,by omega⟩ := by
        apply Fin.ext
        dsimp only
        rw [Finset.card_insert_of_notMem fresh]
        omega
      rw [eq]
      exact E
    intro e he
    rcases Finset.mem_insert.mp he with rfl|he
    · exact touch
    exact (h e he).mono (inc _) (inc _)

include L in
theorem clique (A : Annulus G M q) (depth : p ≤ 2*q) (room : 2*(p*p) < t) :
    Problem.Minor (completeGraph (Fin p)) G := by
  let R := (Finset.univ : Finset (Fin p × Fin p)).filter (fun e => e.1 ≠ e.2)
  have card : R.card ≤ p*p := by
    simpa using Finset.card_filter_le (s:=Finset.univ) (p:=fun e : Fin p × Fin p => e.1 ≠ e.2)
  obtain ⟨_,B,F,h⟩ := L.contacts A depth R (fun _ he => (Finset.mem_filter.mp he).2) (by omega)
  exact ⟨B,F.conn,F.dis,fun i j ij => h (i,j)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ij.ne⟩)⟩

#print axioms Front.ordered
#print axioms Front.contact
#print axioms Schedule
#print axioms contacts
#print axioms clique

end Schedule
end Surface
end GNRS.Bend
