import Proofs.Combinatorics.GNRSColumnGeometryMetric

/-!
# Shortest paths between arbitrary column representatives

To sum transient slopes on a closed ball one needs a path inside the
ball. An approximating sequence of paths might leave it. We prove
attainment at *all* pairs of representatives as in `geometry.tex`,
lines 42–75. Delete repeated columns, then minimize over a compact set
of first-switch heights and remaining lengths. This avoids selecting
a minimizer as a function of a moving endpoint.
-/

noncomputable section
open scoped Classical
namespace GNRS.Column.Root.Links
open SimpleGraph Problem Finset

variable {V : Type*} {G : SimpleGraph V} {l : V → V → ℝ} {o : V}
  {R : Root G l o} {D : R.Links} {i j k : R.Index} {x y z t a b : ℝ}

/-- A column word ending at (j,t), with each column used at most once.
The indices A,i,y,a say that the allowed columns are A, the first
column is i, the first switch has height y and remaining travel a.
For a one-column word y is the destination height and a is zero. -/
inductive Word (D : R.Links) (j : R.Index) (t : ℝ) :
    Finset R.Index → R.Index → ℝ → ℝ → Prop
  | stop {A : Finset R.Index} (mem : j ∈ A) : Word D j t A j t 0
  | via {A : Finset R.Index} {i k : R.Index} {y z b : ℝ}
      (mem : i ∈ A) (sw : D.Switch i k y) (tail : Word D j t (A.erase i) k z b) :
      Word D j t A i y (|z - y| + b)

namespace Word
variable {A B : Finset R.Index}

lemma mem (p : D.Word j t A i y a) : i ∈ A := by
  cases p with
  | stop h => exact h
  | via h _ _ => exact h

/-- A word remains admissible when additional columns are allowed. -/
lemma mono (p : D.Word j t A i y a) (h : A ⊆ B) : D.Word j t B i y a := by
  induction p generalizing B with
  | stop m => exact .stop (h m)
  | via m sw _ ih => exact .via (h m) sw (ih (erase_subset_erase _ h))

/-- The initial vertical approach may start at any height. -/
lemma route (p : D.Word j t A i y a) (x : ℝ) : D.Route i x j t (|y - x| + a) := by
  induction p generalizing x with
  | stop => rw [add_zero]; exact .line ..
  | via _ sw _ ih =>
    have e := ((Route.line (L := D) _ x _).chain (.switch sw)).chain (ih _)
    rw [add_zero] at e
    exact e

/-- Either the word avoids k or a suffix starts on k. In the latter
case the direct vertical distance to that suffix is no larger than the
discarded travel. -/
lemma cut (p : D.Word j t A i y a) (k : R.Index) :
    D.Word j t (A.erase k) i y a ∨
      ∃ z b, D.Word j t A k z b ∧ |z - y| + b ≤ a := by
  induction p with
  | @stop A m =>
    by_cases eq : j = k
    · subst k
      exact .inr ⟨_, _, .stop m, by simp⟩
    exact .inl (.stop (mem_erase.mpr ⟨eq, m⟩))
  | @via A i c y z b m sw tail ih =>
    by_cases eq : i = k
    · subst k
      exact .inr ⟨_, _, .via m sw tail, by simp⟩
    rcases ih with avoids | ⟨w, a, h, cost⟩
    · rw [erase_right_comm] at avoids
      exact .inl (.via (mem_erase.mpr ⟨eq, m⟩) sw avoids)
    · exact .inr ⟨w, a, h.mono (erase_subset _ _), by linarith only [cost, abs_sub_le w z y]⟩

variable [Fintype V]

/-- Prepend a route to a simple word. At a switch into an already-used
column, discard the loop by cutting at the later visit. -/
lemma prepend (r : D.Route i x k z a) (p : D.Word j t univ k y b) :
    ∃ h c, D.Word j t univ i h c ∧ |h - x| + c ≤ a + (|y - z| + b) := by
  induction r generalizing y b with
  | line i x z => exact ⟨y, b, p, by linarith only [abs_sub_le y z x]⟩
  | @switch i k z sw =>
    rcases p.cut i with avoids | ⟨w, c, q, cost⟩
    · exact ⟨_, _, .via (mem_univ _) sw avoids, by simp⟩
    · exact ⟨w, c, q, by linarith only [cost, abs_sub_le w y z]⟩
  | chain _ _ ih ih' =>
    obtain ⟨u, d, q, cost⟩ := ih' p
    obtain ⟨v, e, r, cost'⟩ := ih q
    exact ⟨v, e, r, by linarith⟩

lemma simplify (r : D.Route i x j t a) :
    ∃ h c, D.Word j t univ i h c ∧ |h - x| + c ≤ a := by
  simpa using prepend r (Word.stop (t := t) (mem_univ j))

/-- Compactness of the feasible first-switch data. Each additional
switch is a continuous image of a product of two compact sets.
The union is finite because the next column has finitely many choices. -/
theorem compact (D : R.Links) (j : R.Index) (t : ℝ) (A : Finset R.Index) (i : R.Index) :
    IsCompact {p : ℝ × ℝ | D.Word j t A i p.1 p.2} := by
  induction A using Finset.strongInductionOn generalizing i with
  | _ A ih =>
    by_cases mem : i ∈ A
    · let f (p : ℝ × ℝ × ℝ) := (p.1, |p.2.1 - p.1| + p.2.2)
      have cont : Continuous f := by unfold f; fun_prop
      have eq : {p : ℝ × ℝ | D.Word j t A i p.1 p.2} =
          {p | i = j ∧ p = (t, 0)} ∪
            ⋃ k : R.Index, f '' ({y | D.Switch i k y} ×ˢ
              {p : ℝ × ℝ | D.Word j t (A.erase i) k p.1 p.2}) := by
        ext ⟨y,a⟩
        simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion, Set.mem_image]
        constructor
        · intro h
          cases h with
          | stop => exact .inl ⟨rfl, rfl⟩
          | @via _ _ k _ z b _ sw tail =>
            exact .inr ⟨k, (y,z,b), ⟨sw, tail⟩, rfl⟩
        · rintro (⟨rfl, eq⟩ | ⟨k, ⟨u,z,b⟩, ⟨sw, tail⟩, eq⟩)
          · cases eq
            exact .stop mem
          · cases eq
            exact .via mem sw tail
      rw [eq]
      refine IsCompact.union ?_ (isCompact_iUnion fun k =>
        ((D.compact_switch i k).prod (ih _ (erase_ssubset mem) k)).image cont)
      by_cases e : i = j <;> simp [e]
    · have empty : {p : ℝ × ℝ | D.Word j t A i p.1 p.2} = ∅ :=
        Set.eq_empty_of_forall_notMem fun _ h => mem (Word.mem h)
      rw [empty]
      exact isCompact_empty

end Word

variable [Fintype V]

/-- Every pair of column representatives has an actual shortest route,
even at a zero-cost identification or on a free tail. -/
theorem shortest (D : R.Links) (p q : R.Index × ℝ) :
    D.Route p.1 p.2 q.1 q.2 (D.metric p q) := by
  obtain ⟨a, r⟩ := D.connected p q
  obtain ⟨u, b, w, _⟩ := Word.simplify r
  let cost (z : ℝ × ℝ) := |z.1 - p.2| + z.2
  have cont : Continuous cost := by unfold cost; fun_prop
  obtain ⟨⟨y,c⟩, h, least⟩ := (Word.compact D q.1 q.2 univ p.1).exists_isMinOn
    ⟨(u,b), w⟩ cont.continuousOn
  have path := Word.route h p.2
  have eq : D.metric p q = cost (y,c) := by
    refine le_antisymm (D.metric_le path) (D.le_metric ?_)
    intro a r
    obtain ⟨z, d, w, hd⟩ := Word.simplify r
    exact (least (a := (z,d)) w).trans hd
  rw [eq]
  exact path

#print axioms Word.mem
#print axioms Word.mono
#print axioms Word.route
#print axioms Word.cut
#print axioms Word.prepend
#print axioms Word.simplify
#print axioms Word.compact
#print axioms shortest

end GNRS.Column.Root.Links
