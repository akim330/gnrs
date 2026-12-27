import Proofs.Combinatorics.GNRSGrowCarry
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Adding one surface pattern or one cross

Two families lie on one rim, and read from the cut v all marked sites
of the first precede all those of the second.

If the first is a sequence of g surface patterns read from v and the
second contains one more pattern, together they form g+1 successive
patterns.

If the first contains a cross e₁ < e₂ < e₃ < e₄ and the second contains
q nested crosses read from v, cut the rim just before e₃. The order is
then e₃, e₄, the second family, e₁, e₂. So the cross surrounds the
other q ones and there are q+1 nested crosses. The cut from which the
single cross was read originally does not matter.
-/

namespace GNRS.Bend

variable {n g κ q : ℕ} {F F₁ F₂ N : Family n} {o v : Fin n}

/-- Record one more surface pattern after the earlier ones. -/
theorem Successive.append (S : Successive F₁ v g κ) (hN : Crosscap N κ ∨ Handle N κ)
    [DecidableEq (Chord n)]
    (after : ∀ x y, Marked F₁ x → Marked N y → clock v x < clock v y) :
    Nonempty (Successive (F₁ ∪ N) v (g+1) κ) := by
  refine ⟨⟨Fin.snoc (α := fun _ => Family n) S.part N,?_,?_,?_⟩⟩
  · intro i
    cases i using Fin.lastCases with
    | last => rw [Fin.snoc_last]; exact Finset.subset_union_right
    | cast i => rw [Fin.snoc_castSucc]; exact (S.sub i).trans Finset.subset_union_left
  · intro i
    cases i using Fin.lastCases with
    | last => rw [Fin.snoc_last]; exact hN
    | cast i => rw [Fin.snoc_castSucc]; exact S.thick i
  intro i j ij x y hx hy
  cases i using Fin.lastCases with
  | last => exact (ij.not_ge (Fin.le_last j)).elim
  | cast i =>
    rw [Fin.snoc_castSucc] at hx
    cases j using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last] at hy
      exact after x y (hx.mono (S.sub i)) hy
    | cast j =>
      rw [Fin.snoc_castSucc] at hy
      exact S.before i j (Fin.castSucc_lt_castSucc_iff.mp ij) x y hx hy

/-- Order read from a new cut e, in terms of the order read from v.
Sites from e on come first, and those before e come after them. -/
theorem clock_cut (v e x y : Fin n) :
    clock e x < clock e y ↔
      (clock v e ≤ clock v x ∧ (clock v x < clock v y ∨ clock v y < clock v e)) ∨
      (clock v x < clock v y ∧ clock v y < clock v e) := by
  unfold clock
  split_ifs <;> omega

/-- One cross can be read from every cut. -/
theorem Nested.one_at (h : Nested F 1) (v : Fin n) :
    ∃ a b c d, ({a,c} : Chord n) ∈ F ∧ ({b,d} : Chord n) ∈ F ∧
      clock v a < clock v b ∧ clock v b < clock v c ∧ clock v c < clock v d := by
  obtain ⟨o,A,_⟩ := h
  have ab := A.ab 0
  have bc := A.banks 0 0
  have cd := A.cd 0
  have h₁ : Between (A.a 0) (A.b 0) (A.c 0) := (between_clock o).mpr (.inl ⟨ab,bc⟩)
  have h₂ : Between (A.a 0) (A.c 0) (A.d 0) :=
    (between_clock o).mpr (.inl ⟨ab.trans bc,cd⟩)
  rw [between_clock v] at h₁ h₂
  have hac := A.ac 0
  have hbd := A.bd 0
  have hca := Finset.pair_comm (A.a 0) (A.c 0) ▸ hac
  have hdb := Finset.pair_comm (A.b 0) (A.d 0) ▸ hbd
  -- The first of the four sites after v can be any one of them.
  rcases (by omega :
      (clock v (A.a 0) < clock v (A.b 0) ∧ clock v (A.b 0) < clock v (A.c 0) ∧
        clock v (A.c 0) < clock v (A.d 0)) ∨
      (clock v (A.b 0) < clock v (A.c 0) ∧ clock v (A.c 0) < clock v (A.d 0) ∧
        clock v (A.d 0) < clock v (A.a 0)) ∨
      (clock v (A.c 0) < clock v (A.d 0) ∧ clock v (A.d 0) < clock v (A.a 0) ∧
        clock v (A.a 0) < clock v (A.b 0)) ∨
      (clock v (A.d 0) < clock v (A.a 0) ∧ clock v (A.a 0) < clock v (A.b 0) ∧
        clock v (A.b 0) < clock v (A.c 0))) with t | t | t | t
  · exact ⟨_,_,_,_,hac,hbd,t⟩
  · exact ⟨_,_,_,_,hbd,hca,t⟩
  · exact ⟨_,_,_,_,hca,hdb,t⟩
  exact ⟨_,_,_,_,hdb,hac,t⟩

/-- A cross beside q nested crosses gives q+1 nested crosses. -/
theorem Nested.join [DecidableEq (Chord n)] (h : Nested F₁ 1) (B : CrossPairs F₂ v q)
    (nest : ∀ i j, i < j → clock v (B.d j) < clock v (B.c i))
    (after : ∀ x y, Marked F₁ x → Marked F₂ y → clock v x < clock v y) :
    Nested (F₁ ∪ F₂) (q+1) := by
  obtain ⟨a,b,c,d,ac,bd,ab,bc,cd⟩ := h.one_at v
  have late {z} (hz : Marked F₂ z) : clock v d < clock v z := after _ _ ⟨_,bd,by simp⟩ hz
  have la (i) := late (z := B.a i) ⟨_,B.ac i,by simp⟩
  have lb (i) := late (z := B.b i) ⟨_,B.bd i,by simp⟩
  have lc (i) := late (z := B.c i) ⟨_,B.ac i,by simp⟩
  have ld (i) := late (z := B.d i) ⟨_,B.bd i,by simp⟩
  let A : CrossPairs (F₁ ∪ F₂) c (q+1) :=
    { a := Fin.cons (α := fun _ => Fin n) c B.a
      b := Fin.cons (α := fun _ => Fin n) d B.b
      c := Fin.cons (α := fun _ => Fin n) a B.c
      d := Fin.cons (α := fun _ => Fin n) b B.d
      ac := by
        intro i
        cases i using Fin.cases with
        | zero =>
          simp only [Fin.cons_zero]
          exact Finset.mem_union_left _ (Finset.pair_comm a c ▸ ac)
        | succ i =>
          simp only [Fin.cons_succ]
          exact Finset.mem_union_right _ (B.ac i)
      bd := by
        intro i
        cases i using Fin.cases with
        | zero =>
          simp only [Fin.cons_zero]
          exact Finset.mem_union_left _ (Finset.pair_comm b d ▸ bd)
        | succ i =>
          simp only [Fin.cons_succ]
          exact Finset.mem_union_right _ (B.bd i)
      ab := by
        intro i
        rw [clock_cut v]
        cases i using Fin.cases with
        | zero => simp only [Fin.cons_zero]; omega
        | succ i =>
          simp only [Fin.cons_succ]
          have := la i
          have := B.ab i
          omega
      cd := by
        intro i
        rw [clock_cut v]
        cases i using Fin.cases with
        | zero => simp only [Fin.cons_zero]; omega
        | succ i =>
          simp only [Fin.cons_succ]
          have := lc i
          have := B.cd i
          omega
      gap := by
        intro i j ij
        rw [clock_cut v]
        cases j using Fin.cases with
        | zero => exact (Fin.not_lt_zero i ij).elim
        | succ j =>
          have := la j
          cases i using Fin.cases with
          | zero => simp only [Fin.cons_zero,Fin.cons_succ]; omega
          | succ i =>
            simp only [Fin.cons_succ]
            have := lb i
            have := B.gap (Fin.succ_lt_succ_iff.mp ij)
            omega
      banks := by
        intro i j
        rw [clock_cut v]
        cases i using Fin.cases with
        | zero =>
          cases j using Fin.cases with
          | zero => simp only [Fin.cons_zero]; omega
          | succ j =>
            simp only [Fin.cons_zero,Fin.cons_succ]
            have := lc j
            omega
        | succ i =>
          have := lb i
          cases j using Fin.cases with
          | zero => simp only [Fin.cons_zero,Fin.cons_succ]; omega
          | succ j =>
            simp only [Fin.cons_succ]
            have := B.banks i j
            omega }
  refine ⟨c,A,?_⟩
  intro i j ij
  rw [clock_cut v]
  cases j using Fin.cases with
  | zero => exact (Fin.not_lt_zero i ij).elim
  | succ j =>
    have := ld j
    cases i using Fin.cases with
    | zero => simp only [A,Fin.cons_zero,Fin.cons_succ]; omega
    | succ i =>
      simp only [A,Fin.cons_succ]
      have := nest i j (Fin.succ_lt_succ_iff.mp ij)
      omega

#print axioms Successive.append
#print axioms clock_cut
#print axioms Nested.one_at
#print axioms Nested.join

end GNRS.Bend
