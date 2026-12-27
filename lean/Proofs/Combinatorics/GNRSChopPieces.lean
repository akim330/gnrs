import Proofs.Combinatorics.GNRSChopGrid

/-!
# A common finite family of partitions

Use all Boolean strings of length `n`. The bit in one round is shared
across every piece. To prove padding at a fixed center, follow the
component containing that center, choosing one favorable bit at each
step. Every short trip starting there stays inside the component.
-/

noncomputable section
namespace GNRS.Chop
open SimpleGraph

variable {V : Type*} [MetricSpace V] {G : SimpleGraph V} {U W : Set V}
  {r : ℝ} {n : ℕ} {x y : V}

/-- The coins for the finite family, with a unique empty word. -/
abbrev Word (n : ℕ) := Fin n → Bool

/-- The name of a part is its actual vertex set. -/
structure Pieces (G : SimpleGraph V) (U : Set V) (n : ℕ) (r : ℝ)
    (B : Word n → V → Set V) : Prop where
  mem : ∀ c x, x ∈ U → x ∈ B c x
  stable : ∀ c x, x ∈ U → ∀ y ∈ B c x, B c x = B c y
  steps : ∀ c x, x ∈ U → Steps G r n U (B c x)
  conn : ∀ c x, x ∈ U → (G.induce (B c x)).Connected
  pad : ∀ x ∈ U, ∃ c, ∀ y l, Trip G U x y l → l ≤ r / 8 → y ∈ B c x

/-- For the next round, reuse the *same* choice for every occurrence
of a given component. Otherwise the assignment need not be constant
on parts. -/
theorem pieces [Fintype V] (G : SimpleGraph V) (hr : 0 < r) (n : ℕ) :
    ∃ B : Set V → Word n → V → Set V,
    ∀ U, (G.induce U).Connected → Pieces G U n r (B U) := by
  classical
  induction n with
  | zero =>
    refine ⟨fun U _ _ => U, fun U hc =>
      ⟨fun _ _ h => h, fun _ _ _ _ _ => rfl, fun _ _ _ => .zero _,
       fun _ _ _ => hc, fun _ _ => ?_⟩⟩
    exact ⟨fun _ => false, fun _ _ p _ => p.dst⟩
  | succ n ih =>
    obtain ⟨B, hb⟩ := ih
    suffices ∀ U, ∃ P : Word (n+1) → V → Set V,
        (G.induce U).Connected → Pieces G U (n+1) r P by
      choose P hP using this
      exact ⟨P, hP⟩
    intro U
    by_cases hc : (G.induce U).Connected
    case neg => exact ⟨fun _ _ => ∅, fun h => (hc h).elim⟩
    obtain ⟨D⟩ := Radial.exists_of_connected hc
    let tail := fun (c : Word (n+1)) (j : Fin n) => c j.succ
    refine ⟨fun c x => B (D.piece r (c 0) x) (tail c) x, fun _ => ⟨?_, ?_, ?_, ?_, ?_⟩⟩
    · exact fun c _ hx => (hb _ (D.piece_conn hr (c 0) hx)).mem _ _ (D.piece_mem hr _ hx)
    · intro c x hx y hy
      have h := hb _ (D.piece_conn hr (c 0) hx)
      have hm := D.piece_mem hr (c 0) hx
      have hy' := (h.steps (tail c) x hm).sub hy
      change B _ _ _ = B _ _ _
      rw [← D.piece_eq hr (c 0) hy']
      exact h.stable _ _ hm _ hy
    · intro c x hx
      exact .next D (D.band_mem hr (c 0) hx)
        ((hb _ (D.piece_conn hr (c 0) hx)).steps _ _ (D.piece_mem hr _ hx))
    · exact fun c _ hx => (hb _ (D.piece_conn hr (c 0) hx)).conn _ _ (D.piece_mem hr _ hx)
    · intro x hx
      obtain ⟨i, hi⟩ := D.piece_pad hr x
      obtain ⟨c, hc'⟩ := (hb _ (D.piece_conn hr i hx)).pad _ (D.piece_mem hr _ hx)
      refine ⟨Fin.cases i c, ?_⟩
      intro y l p hl
      simpa only [tail, Fin.cases_zero, Fin.cases_succ] using hc' y l (hi y l p hl) hl

/-- Connected weak-diameter pieces of the graph of short edges,
without a connectedness assumption on that graph. -/
theorem short_pieces [Fintype V] (short : Short G r) (hr : 0 < r)
    (ex : ¬ Problem.Minor (⊤ : SimpleGraph (Fin n)) G) :
    ∃ B : Word n → V → Set V,
      (∀ c x, x ∈ B c x) ∧
      (∀ c x, ∀ y ∈ B c x, B c x = B c y) ∧
      (∀ c x, (G.induce (B c x)).Connected) ∧
      (∀ c x, ∀ y ∈ B c x, dist x y ≤ factor n * r) ∧
      (∀ x, ∃ c, ∀ y l, Trip G Set.univ x y l → l ≤ r / 8 → y ∈ B c x) := by
  obtain ⟨P, hp⟩ := pieces G hr n
  let C := cell G Set.univ
  have hm (x) : x ∈ C x := mem_cell G (Set.mem_univ x)
  have h (x) : Pieces G (C x) n r (P (C x)) :=
    hp _ (cell_connected G (Set.mem_univ x))
  refine ⟨fun c x => P (C x) c x, fun c x => (h x).mem c _ (hm x), ?_,
    fun c x => (h x).conn c _ (hm x), ?_, ?_⟩
  · intro c x y hy
    have eq : C x = C y := cell_eq (((h x).steps c _ (hm x)).sub hy)
    exact ((h x).stable c x (hm x) y hy).trans (congrArg (fun U => P U c y) eq)
  · exact fun c x _ hy => ((h x).steps c _ (hm x)).diameter short hr ex
      ((h x).conn c _ (hm x)) ((h x).mem c _ (hm x)) hy
  · intro x
    obtain ⟨c, hc⟩ := (h x).pad _ (hm x)
    exact ⟨c, fun y l p hl => hc y l p.in_cell hl⟩

/-- Remove edges longer than the chopping width before the first round. -/
def prune (G : SimpleGraph V) (r : ℝ) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ dist x y ≤ r
  symm := ⟨fun _ _ e => ⟨e.1.symm, (dist_comm _ _).trans_le e.2⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

lemma prune_excludes (r : ℝ) (ex : ¬ Problem.Minor (⊤ : SimpleGraph (Fin n)) G) :
    ¬ Problem.Minor (⊤ : SimpleGraph (Fin n)) (prune G r) := by
  rintro ⟨B, conn, disj, touch⟩
  refine ex ⟨B, fun i => (conn i).mono ?_, disj, ?_⟩
  · exact fun _ _ e => e.1
  · intro i j h
    obtain ⟨v, hv, w, hw, e⟩ := touch i j h
    exact ⟨v, hv, w, hw, e.1⟩

lemma Trip.prune_short {l : ℝ} (p : Trip G U x y l) (h : l ≤ r) :
    Trip (prune G r) U x y l := by
  induction p with
  | stay hx => exact .stay hx
  | @step x y z a hx e p ih =>
    have ha := dist_nonneg.trans p.chord
    exact .step hx ⟨e, by linarith only [ha, h]⟩
      (ih (by linarith only [dist_nonneg (x := x) (y := y), h]))

#print axioms pieces
#print axioms short_pieces
#print axioms prune_excludes
#print axioms Trip.prune_short

end GNRS.Chop
