import Proofs.Combinatorics.GNRSColumnBand
import Proofs.Combinatorics.GNRSColumnSchedule

/-!
# Cutting the cyclic order at an arbitrary distance source

The same contour must serve all sources and targets in `ordered.tex`.
We rotate the given linear numbering, keeping every switch noncrossing.
A switch forces a lower bound on all intervening distance values by
connectivity of strict sublevels. We also supply the geometric barrier
of `Schedule.Hit` directly from a separating terminal chord.
-/

noncomputable section
namespace GNRS.Column.Root.Contour
open SimpleGraph Problem Links
variable {V : Type*} {G : SimpleGraph V} {l : V → V → ℝ} {o : V}
  {R : Root G l o} (D : R.Contour) {a p q i j : R.Index} {t u : ℝ}

/-- A terminal link separates the two open sides at its tip. Choose
as the side to exit whichever open side contains x. -/
theorem barrier [Fintype V] {x y : V} (order : D.rank a < D.rank (R.mate a))
    (sep : let inside := fun i => D.rank a < D.rank i ∧ D.rank i < D.rank (R.mate a)
           let outside := fun i => D.rank i < D.rank a ∨ D.rank (R.mate a) < D.rank i
           (inside (.inl x) ∧ outside (.inl y)) ∨ (outside (.inl x) ∧ inside (.inl y))) :
    D.links.Barrier x y (a, R.top a) := by
  have tip : D.link (D.rank a) (D.rank (R.mate a)) := ⟨a, _, rfl, rfl, .inr rfl⟩
  have meet (v : R.Index) (s : ℝ) (bound : s ≤ R.top v)
      (eq : D.rank v = D.rank a ∨ D.rank v = D.rank (R.mate a)) :
      s ≤ R.top a ∧ (v = a ∨ D.links.Switch v a (R.top a)) := by
    rcases eq.imp (fun h => D.inj h) (fun h => D.inj h) with rfl | rfl
    · exact ⟨bound, .inl rfl⟩
    rw [R.top_mate] at bound
    exact ⟨bound, .inr (D.links.reverse_switch (.inr ⟨rfl, rfl⟩))⟩
  dsimp only at sep
  rcases sep with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · refine ⟨fun v => D.rank a < D.rank v ∧ D.rank v < D.rank (R.mate a), hx,
      by dsimp; omega, ?_⟩
    intro u v s sw hu hv
    have cut := D.noncrossing _ _ _ _ tip (D.switch_link sw) hu.1 hu.2
    exact meet v s (D.links.switch_bound (D.links.reverse_switch sw)).2 (by omega)
  · refine ⟨fun v => D.rank v < D.rank a ∨ D.rank (R.mate a) < D.rank v, hx,
      by dsimp; omega, ?_⟩
    intro u v s sw hu hv
    have cut := D.noncrossing _ _ _ _ tip (D.switch_link (D.links.reverse_switch sw))
    exact meet v s (D.links.switch_bound (D.links.reverse_switch sw)).2 (by omega)

variable [Fintype V]

/-- Finite ranks admit a common shift large enough to put all columns
to the left of the source after all columns to its right. -/
def period : ℕ := by
  classical
  exact Finset.univ.sup D.rank + 1

lemma below (i : R.Index) : D.rank i < D.period := by
  classical
  unfold period
  exact Nat.lt_succ_of_le (Finset.le_sup (f := D.rank) (Finset.mem_univ i))

/-- First rank is the source rank. Gaps in the numbering are harmless. -/
def pos (a i : R.Index) : ℕ :=
  if D.rank i < D.rank a then D.rank i + D.period else D.rank i

lemma first (a i : R.Index) : D.pos a a ≤ D.pos a i := by
  have := D.below a
  unfold pos
  split_ifs <;> omega

lemma unique (a : R.Index) : Function.Injective (D.pos a) := by
  intro x y eq
  apply D.inj
  have := D.below x
  have := D.below y
  unfold pos at eq
  split_ifs at eq <;> omega

/-- Three increasing ranks after rotation were cyclically ordered
before rotation. This avoids imposing a special origin on the input. -/
lemma cyclic (h : D.pos a p < D.pos a i) (k : D.pos a i < D.pos a q) :
    (D.rank p < D.rank i ∧ D.rank i < D.rank q) ∨
    (D.rank i < D.rank q ∧ D.rank q < D.rank p) ∨
    (D.rank q < D.rank p ∧ D.rank p < D.rank i) := by
  have hp := D.below p
  have hi := D.below i
  have hq := D.below q
  unfold pos at h k
  split_ifs at h k <;> omega

/-- A switch cannot jump across a second switch, for any chosen cut. -/
lemma no_jump (pq : D.links.Switch p q t) (ij : D.links.Switch i j u)
    (left : D.pos a p < D.pos a i) (right : D.pos a i < D.pos a q)
    (other : D.pos a j < D.pos a p ∨ D.pos a q < D.pos a j) : False := by
  have c := D.cyclic left right
  have d : (D.rank q < D.rank j ∧ D.rank j < D.rank p) ∨
      (D.rank j < D.rank p ∧ D.rank p < D.rank q) ∨
      (D.rank p < D.rank q ∧ D.rank q < D.rank j) := by
    rcases other with h | h
    · have := D.cyclic h (left.trans right)
      omega
    · have := D.cyclic (left.trans right) h
      omega
  have h₁ := D.noncrossing _ _ _ _ (D.switch_link pq) (D.switch_link ij)
  have h₂ := D.noncrossing _ _ _ _ (D.switch_link (D.links.reverse_switch pq))
    (D.switch_link (D.links.reverse_switch ij))
  omega

/-- No column inside a switch interval can have strictly smaller
distance than the two switch endpoints at their common height. -/
theorem collision {I : Set ℝ} {h B : ℝ} (ht : t ∈ I) (sw : D.links.Switch p q t)
    (left : D.pos a p ≤ D.pos a i) (right : D.pos a i ≤ D.pos a q) :
    D.links.capped I a h B p t ≤ D.links.capped I a h B i t := by
  rcases left.eq_or_lt with e | l
  · exact (D.unique a e) ▸ le_rfl
  rcases right.eq_or_lt with e | r
  · rw [D.unique a e, capped_switch sw]
  by_contra! low
  have path := sublevel ht low (D.links.capped_le ..)
  obtain ⟨v, w, vlow, _, ⟨s, step⟩, hv, out⟩ := path.exit
    (fun z => ¬ (D.pos a p < D.pos a z ∧ D.pos a z < D.pos a q))
    (fun h => (D.first a p).not_gt h.1) (not_not.mpr ⟨l,r⟩)
  obtain ⟨lo, hi⟩ := not_not.mp out
  have hv' := D.links.capped_switch (a := a) (I := I) (h := h) (B := B) sw
  change D.links.capped I a h B v t < D.links.capped I a h B p t at vlow
  have vp : D.pos a v ≠ D.pos a p := fun eq => (D.unique a eq ▸ vlow : _ < _).false
  have vq : D.pos a v ≠ D.pos a q := by
    intro eq
    rw [D.unique a eq, hv'] at vlow
    exact lt_irrefl _ vlow
  exact D.no_jump sw (D.links.reverse_switch step) lo hi (by omega)

#print axioms barrier
#print axioms below
#print axioms first
#print axioms unique
#print axioms cyclic
#print axioms no_jump
#print axioms collision

end GNRS.Column.Root.Contour
