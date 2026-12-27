import Proofs.Combinatorics.GNRSStripScreen

/-!
# A quiet window with attachment witnesses

Reserve six more discarded windows per deleted vertex. This
costs only an additive term in the number of required windows.
The same quantitative strip width and bars per window suffice.
-/

noncomputable section
namespace GNRS.Strip
open SimpleGraph Disc Flat Set List

variable {V : Type*} {G : SimpleGraph V} {S K R J Z : Set V}
    {p w h k n d a c q n' d' a' c' : ℕ} {U : Channel G n d} {s : Survey U S K a c}
    {T : Channel G n' d'} {z : Survey T S J a' c'}
    {M : Belt G S p w h k} {m : Marks M R} {rev : Bool}
    {o : Fin n} {f : Fin w → Fin n} {i : Fin q} {A B : List V} {W : Blocks w q}
    {b : Fin n'} {g : Fin w → Fin n'}


/-- Each of at most twice the jump threshold many deletions can
cost at most six further windows. -/
def windows (p : ℕ) := cost p+12*Mesh.jumpCost p

def guardedWidth (p t : ℕ) := windows p*(t+15)

def guarded (t : ℕ) (wide : guardedWidth p t ≤ w) : Blocks w (windows p) where
  left i := i.val*(t+15)+3
  right i := i.val*(t+15)+t+12
  start _ := by omega
  ordered _ := by omega
  stop i := by
    have bound := (Nat.mul_le_mul_right (t+15) i.isLt).trans wide
    rw [Nat.succ_mul] at bound
    omega
  gap i j lt := by
    have bound := Nat.mul_le_mul_right (t+15) (show i.val+1 ≤ j.val from lt)
    rw [Nat.succ_mul] at bound
    omega

theorem Belt.witnesses (M : Belt G S p w h k) (W : Blocks w q)
    (R : Fin q → Set V) (dis : ∀ i j, i ≠ j → Disjoint (R i) (R j))
    (wide : windows p ≤ q) (excluded : ¬ Problem.Minor (completeGraph (Fin p)) G) :
    ∃ (Z : Finset V) (i : Fin q), Z.card ≤ 2*Mesh.jumpCost p ∧
      Disjoint (R i) (Z : Set V) ∧ M.Flanked W Z i := by
  have sparse : (M.layers W).Sparse G (Mesh.jumpCost p) := by
    intro l hl P packed
    exact lt_of_not_ge (fun a => excluded ((M.aligned W hl).clique packed a))
  obtain ⟨Z,E,small,limit,survives⟩ := (M.layers W).screen sparse
  obtain ⟨F,card,fresh⟩ := undamaged R dis Z
  obtain ⟨H,extra,flank⟩ := M.filter W Z
  have enough : (E ∪ F ∪ H).card+Bend.PairGrid.needed p ≤ q := by
    have := Finset.card_union_le E F
    have := Finset.card_union_le (E ∪ F) H
    unfold windows cost at wide
    omega
  obtain ⟨i,out,quiet⟩ := M.quiet W excluded (E ∪ F ∪ H) enough
    (fun i h => survives i (fun t => h (Finset.mem_union_left _ (Finset.mem_union_left _ t))))
  simp only [Finset.mem_union,not_or] at out
  exact ⟨Z,i,small,fresh i out.1.2,flank i out.2 quiet⟩

#print axioms windows
#print axioms guardedWidth
#print axioms guarded
#print axioms Belt.witnesses
end GNRS.Strip
