import Proofs.Combinatorics.GNRSFlatMesh
import Proofs.Combinatorics.GNRSBendES

/-!
# Ordered selections of jump endpoints

When one coordinate may repeat, two successive Erdős–Szekeres
selections, breaking ties in opposite orders, give a strictly monotone
or a constant subsequence. For projected jump intervals we use the
usual greedy interval packing argument, retaining the original indices.
-/

namespace GNRS.Flat.Mesh

variable {α : Type*} {k w : ℕ}

private theorem tag_lt {x y a b : ℕ} (bound : x < w) (lt : a < b) :
    a*w+x < b*w+y := by
  have h := Nat.mul_le_mul_right w (show a+1 ≤ b from lt)
  rw [Nat.succ_mul] at h
  omega

private theorem tag_inj (x y : α → ℕ) (ix : Function.Injective x)
    (bound : ∀ a, x a < w) : Function.Injective (fun a => y a*w + x a) := by
  intro a b eq
  dsimp only at eq
  rcases lt_trichotomy (y a) (y b) with lt | same | gt
  · exact ((tag_lt (bound a) lt).ne eq).elim
  · rw [same] at eq
    exact ix (Nat.add_left_cancel eq)
  exact ((tag_lt (bound b) gt).ne eq.symm).elim

/-- Three possible homogeneous orders, with the first coordinate
strictly increasing in every case. -/
theorem sort3 [Fintype α] (x y : α → ℕ) (ix : Function.Injective x)
    (bound : ∀ a, x a < w) (hk : 1 ≤ k) (large : sortCost k ≤ Fintype.card α) :
    ∃ f : Fin k → α, StrictMono (x ∘ f) ∧
      (StrictMono (y ∘ f) ∨ StrictAnti (y ∘ f) ∨ ∀ i j, y (f i) = y (f j)) := by
  let n := (k-1)*(k-1)+1
  have big : (n-1)*(k-1) < Fintype.card α := large
  rcases Bend.finite_es _ _ ix (tag_inj x y ix bound) (show 1 ≤ n by unfold n; omega) hk big with
    ⟨f,inc,up⟩ | ⟨f,inc,down⟩
  · have weak : Monotone (y ∘ f) := by
      intro i j ij
      rcases ij.eq_or_lt with rfl | lt
      · exact le_rfl
      exact le_of_not_gt (fun h => (up lt).not_ge (tag_lt (bound _) h).le)
    let rev (i) := w-1-x (f i)
    have rev_bound (i) : rev i < w := by have := bound (f i); unfold rev; omega
    have rev_anti : StrictAnti rev := by
      intro i j ij
      have less : x (f i) < x (f j) := inc ij
      have := bound (f j)
      unfold rev
      omega
    have size : (k-1)*(k-1) < Fintype.card (Fin n) := by
      rw [Fintype.card_fin]
      exact Nat.lt_succ_self _
    rcases Bend.finite_es _ _ inc.injective
      (tag_inj rev (y ∘ f) rev_anti.injective rev_bound) hk hk size with
      ⟨g,h,more⟩ | ⟨g,h,less⟩
    · refine ⟨f ∘ g,h,.inl ?_⟩
      intro i j ij
      have e : g i < g j := inc.lt_iff_lt.mp (h ij)
      apply lt_of_le_of_ne (weak e.le)
      intro equal
      have a : (y ∘ f) (g i)*w + rev (g i) < (y ∘ f) (g j)*w + rev (g j) := more ij
      rw [equal] at a
      exact (rev_anti e).not_ge (Nat.lt_of_add_lt_add_left a).le
    have same (i j) (ij : i < j) : y (f (g i)) = y (f (g j)) := by
      have e : g i < g j := inc.lt_iff_lt.mp (h ij)
      exact le_antisymm (weak e.le)
        (le_of_not_gt (fun h => (less ij).not_ge (tag_lt (rev_bound _) h).le))
    refine ⟨f ∘ g,h,.inr (.inr ?_)⟩
    intro i j
    rcases lt_trichotomy i j with lt | rfl | gt
    · exact same _ _ lt
    · rfl
    exact (same _ _ gt).symm
  refine ⟨f,inc,.inr (.inl ?_)⟩
  intro i j ij
  have lt : y (f j)*w + x (f j) < y (f i)*w + x (f i) := down ij
  rcases lt_trichotomy (y (f j)) (y (f i)) with h | eq | gt
  · exact h
  · rw [eq] at lt
    exact ((inc ij).not_ge (Nat.lt_of_add_lt_add_left lt).le).elim
  exact (lt.not_ge (tag_lt (bound _) gt).le).elim

/-- Greedily keep the interval with least right endpoint, then recur
strictly to its right. Every discarded interval contains that endpoint.
Thus either many are discarded at once or k choices can be made. -/
theorem pack_intervals (L R : α → ℕ) (S : Finset α) {b : ℕ} (hb : 0 < b)
    (proper : ∀ i ∈ S, L i ≤ R i) (large : k*b ≤ S.card) :
    (∃ f : Fin k → α, (∀ i, f i ∈ S) ∧ ∀ i j, i < j → R (f i) < L (f j)) ∨
    (∃ z, ∃ U ⊆ S, b ≤ U.card ∧ ∀ i ∈ U, L i ≤ z ∧ z ≤ R i) := by
  induction k generalizing S with
  | zero => exact .inl ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | succ k ih =>
    rw [Nat.succ_mul] at large
    have some := Finset.card_pos.mp (show 0 < S.card by omega)
    obtain ⟨p,hp,minimum⟩ := S.exists_min_image R some
    let U := S.filter (fun i => L i ≤ R p)
    let V := S.filter (fun i => ¬ L i ≤ R p)
    by_cases big : b ≤ U.card
    · refine .inr ⟨R p,U,Finset.filter_subset _ _,big,?_⟩
      intro i hi
      obtain ⟨h,e⟩ := Finset.mem_filter.mp hi
      exact ⟨e,minimum i h⟩
    have count : U.card + V.card = S.card :=
      Finset.card_filter_add_card_filter_not (fun i => L i ≤ R p)
    have sub : V ⊆ S := Finset.filter_subset _ _
    rcases ih V (fun i hi => proper i (sub hi)) (by omega) with
      ⟨f,h,sep⟩ | ⟨z,T,tv,bd,hi⟩
    · refine .inl ⟨Fin.cons (α := fun _ => α) p f,?_,?_⟩
      · intro i
        cases i using Fin.cases with
        | zero => simpa only [Fin.cons_zero] using hp
        | succ i => simpa only [Fin.cons_succ] using sub (h i)
      intro i j ij
      cases j using Fin.cases with
      | zero => exact (Fin.not_lt_zero i ij).elim
      | succ j =>
        cases i using Fin.cases with
        | zero =>
          simp only [Fin.cons_zero,Fin.cons_succ]
          exact lt_of_not_ge (Finset.mem_filter.mp (h j)).2
        | succ i => simpa only [Fin.cons_succ] using sep i j (Fin.succ_lt_succ_iff.mp ij)
    exact .inr ⟨z,T,tv.trans sub,bd,hi⟩

#print axioms sort3
#print axioms pack_intervals

end GNRS.Flat.Mesh
