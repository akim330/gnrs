import Proofs.Combinatorics.GNRSStripArea

/-!
# Keeping witnesses on both sides of the chosen window

For every deleted vertex discard the first five windows touching
it and also the last. Any deleted vertex still needed by the
chosen window has earlier and later witnesses. Five earlier
witnesses allow three distinct path tests and their intervening
guards, even when the two banks use the same wheel.
-/

noncomputable section
open scoped Classical
namespace GNRS.Strip
open SimpleGraph Disc Flat Set List

variable {V : Type*} {G : SimpleGraph V} {S Z : Set V}
    {p w h k n : ℕ} {W : Blocks w n} {M : Belt G S p w h k} {i : Fin n}

/-- Retain all but at most m smallest indices in A. -/
private theorem earlier (m : ℕ) (A : Finset (Fin n)) :
    ∃ E : Finset (Fin n), E.card ≤ m ∧ ∀ i ∈ A, i ∉ E →
      ∃ j : Fin m → Fin n, StrictMono j ∧ ∀ r, j r ∈ A ∧ j r < i := by
  rcases le_or_gt A.card m with h|h
  · exact ⟨A,h,fun _ t b => (b t).elim⟩
  let f := A.orderEmbOfFin rfl
  let g := fun i : Fin m => f (i.castLE h.le)
  have mono : StrictMono g := fun _ _ lt => f.strictMono lt
  refine ⟨Finset.univ.image g,Finset.card_image_le.trans (by simp),?_⟩
  intro i ai out
  obtain ⟨u,_,rfl⟩ := (Finset.mem_image.mp
    (show i ∈ Finset.univ.image f from by simpa [f,Finset.image_orderEmbOfFin_univ] using ai))
  have bound : m ≤ u.val := by
    by_contra! t
    exact out (Finset.mem_image.mpr ⟨⟨u.val,t⟩,Finset.mem_univ _,rfl⟩)
  refine ⟨g,mono,fun r => ⟨A.orderEmbOfFin_mem _ _,f.strictMono ?_⟩⟩
  exact r.isLt.trans_le bound

/-- All but six indices have ordered neighbors whenever they
belong to the specified subset. -/
private lemma extremes (A : Finset (Fin n)) :
    ∃ E : Finset (Fin n), E.card ≤ 6 ∧ ∀ i ∈ A, i ∉ E →
      (∃ j : Fin 5 → Fin n, StrictMono j ∧ ∀ r, j r ∈ A ∧ j r < i) ∧
      ∃ l ∈ A, i < l := by
  obtain ⟨E,small,h⟩ := earlier 5 A
  by_cases ne : A.Nonempty
  · refine ⟨insert (A.max' ne) E,(Finset.card_insert_le _ _).trans (by omega),?_⟩
    intro i m q
    rw [Finset.mem_insert,not_or] at q
    exact ⟨h i m q.2,_,A.max'_mem ne,(A.le_max' i m).lt_of_ne q.1⟩
  exact ⟨∅,by simp,fun i m => (ne ⟨i,m⟩).elim⟩

namespace Belt

/-- The index of the chosen window is strictly between five
earlier contacts and a later contact of each necessary vertex. -/
structure Flanked (M : Belt G S p w h k) (W : Blocks w n) (Z : Set V) (i : Fin n) : Prop
    extends M.Quiet W Z i where
  earlier : ∀ z ∈ Z, M.sees W Z i z → ∃ j : Fin 5 → Fin n, StrictMono j ∧
    ∀ r, M.Quiet W Z (j r) ∧ M.sees W Z (j r) z ∧ j r < i
  later : ∀ z ∈ Z, M.sees W Z i z →
    ∃ l, M.Quiet W Z l ∧ M.sees W Z l z ∧ i < l

lemma filter (M : Belt G S p w h k) (W : Blocks w n) (Z : Finset V) :
    ∃ E : Finset (Fin n), E.card ≤ Z.card*6 ∧
      ∀ i ∉ E, M.Quiet W Z i → M.Flanked W Z i := by
  let A := fun z => Finset.univ.filter (fun i => M.Quiet W Z i ∧ M.sees W Z i z)
  choose E size h using fun z => extremes (A z)
  refine ⟨Z.biUnion E,?_,?_⟩
  · refine (Finset.card_biUnion_le).trans ?_
    exact (Finset.sum_le_sum (s := Z) (f := fun z => (E z).card) (g := fun _ => 6)
      (fun z _ => size z)).trans (by simp)
  intro i out q
  have spec (z) (m : z ∈ Z) (t : M.sees W Z i z) :=
    h z i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,q,t⟩)
      (fun b => out (Finset.mem_biUnion.mpr ⟨z,m,b⟩))
  refine ⟨q,?_,?_⟩
  · intro z m t
    obtain ⟨j,r,h⟩ := (spec z m t).1
    refine ⟨j,r,fun k => ?_⟩
    obtain ⟨u,v⟩ := (Finset.mem_filter.mp (h k).1).2
    exact ⟨u,v,(h k).2⟩
  intro z m t
  obtain ⟨j,h,l⟩ := (spec z m t).2
  obtain ⟨u,v⟩ := (Finset.mem_filter.mp h).2
  exact ⟨_,u,v,l⟩

#print axioms Flanked
#print axioms filter
end Belt
end GNRS.Strip
