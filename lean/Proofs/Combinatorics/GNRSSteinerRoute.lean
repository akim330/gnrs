import Proofs.Combinatorics.GNRSSteinerAreas

/-!
# Replacing a walk with a route through few clusters

A route of budget `n` uses at most `n` cluster names and has cost at
most `n` times the chosen scale. A single edge can use two names.
An excursion between two occurrences of a name can be replaced by a
single-cluster walk. The first and last visits from
`GNRSSteinerWalk` allow us to count distinct marked names even when
there are many intervening visits.
-/

noncomputable section
open scoped Classical
namespace GNRS.Steiner
open SimpleGraph Problem Finset

variable {V : Type*} {G : SimpleGraph V} {l : V → V → ℝ}
  {c : V → V} {a d : ℝ} {m n : ℕ} {x y z : V}

/-- The budget measures both cost and the number of distinct names. -/
def Route (G : SimpleGraph V) (l : V → V → ℝ) (c : V → V) (a : ℝ)
    (n : ℕ) (x y : V) : Prop :=
  ∃ (p : G.Walk x y) (I : Finset V), Signed.cost l p ≤ (n : ℝ) * a ∧ I.card ≤ n ∧
    ∀ z ∈ p.support, c z ∈ I

namespace Route

theorem mono (ha : 0 < a) (le : m ≤ n) (H : Route G l c a m x y) :
    Route G l c a n x y := by
  obtain ⟨p, I, lp, hi, cover⟩ := H
  exact ⟨p, I, lp.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr le) ha.le),
    hi.trans le, cover⟩

theorem append (H : Route G l c a m x y) (H' : Route G l c a n y z) :
    Route G l c a (m + n) x z := by
  obtain ⟨p, I, lp, hi, cp⟩ := H
  obtain ⟨q, J, lq, hj, cq⟩ := H'
  refine ⟨p.append q, I ∪ J, ?_, (card_union_le _ _).trans (Nat.add_le_add hi hj), ?_⟩
  · rw [Signed.cost_append, Nat.cast_add, add_mul]
    exact add_le_add lp lq
  · intro v hv
    rw [Walk.mem_support_append_iff] at hv
    exact mem_union.mpr (hv.imp (cp v) (cq v))

theorem edge (ha : 0 < a) (c : V → V) (e : G.Adj x y) (he : l x y ≤ a) :
    Route G l c a 2 x y := by
  refine ⟨.cons e .nil, {c x, c y}, ?_, ?_, ?_⟩
  · simp only [Signed.cost_cons, Signed.cost_nil, Nat.cast_ofNat]
    linarith
  · exact (card_insert_le _ _).trans (by simp)
  · simp

variable {Z A : Set V}

/-- Start at the first marked vertex, paying for the unmarked prefix
and the entering edge. If no mark occurs, use the gap estimate. -/
theorem enter (hl : Lengths G l) (ha : 0 < a) (le : d ≤ a)
    (same : ∀ v w, c v = c w → Route G l c a 1 v w)
    (gap : ∀ v w (q : G.Walk v w), Inside Z q → Signed.cost l q ≤ d →
      Inside Aᶜ q → Route G l c a n v w)
    (p : G.Walk x y) (hz : Inside Z p) (lp : Signed.cost l p ≤ d) :
    Route G l c a n x y ∨ ∃ (v : V) (r : G.Walk v y), v ∈ A ∧ r.support ⊆ p.support ∧
      Signed.cost l r ≤ d ∧ Route G l c a (n + 2) x v := by
  by_cases hx : x ∈ A
  · exact .inr ⟨x, p, hx, fun _ h => h, lp, (same _ _ rfl).mono ha (by omega)⟩
  rcases first_exit Aᶜ p hx with all | ⟨v, w, q, e, r, rfl, hq, hw⟩
  · exact .inl (gap _ _ p hz lp all)
  rw [Signed.cost_append, Signed.cost_cons] at lp
  have lq := hl.cost_nonneg q
  have lr := hl.cost_nonneg r
  have he := hl.pos _ _ e
  refine .inr ⟨w, r, by simpa using hw, ?_, by linarith, ?_⟩
  · exact fun _ h => Walk.support_subset_support_append_right _ _
      (r.support_subset_support_cons e h)
  · exact (gap _ _ q hz.prefix (by linarith) hq).append (edge ha c e (by linarith))

/-- Pay for one gap, the entering edge, a single cluster, and the
leaving edge. The remaining suffix has lost at least that one name. -/
theorem charge (hl : Lengths G l) (ha : 0 < a) (le : d ≤ a)
    (same : ∀ v w, c v = c w → Route G l c a 1 v w)
    (gap : ∀ v w (q : G.Walk v w), Inside Z q → Signed.cost l q ≤ d →
      Inside Aᶜ q → Route G l c a n v w)
    (p : G.Walk x y) (hz : Inside Z p) (lp : Signed.cost l p ≤ d)
    (I : Finset V) (cover : ∀ z ∈ p.support, z ∈ A → c z ∈ I) :
    Route G l c a (n + I.card * (n + 5)) x y := by
  induction I using Finset.strongInductionOn generalizing x with
  | _ I ih =>
    rcases enter hl ha le same gap p hz lp with all | ⟨v, s, hv, hs, ls, first⟩
    · exact all.mono ha (Nat.le_add_right _ _)
    have hi := cover _ (hs s.start_mem_support) hv
    rw [← card_erase_add_one hi, Nat.add_mul, one_mul]
    rcases last_visit {z | z ∈ A ∧ c v = c z} s ⟨hv, rfl⟩ with hy |
      ⟨w, u, q, e, r, eq, last, hr⟩
    · exact (first.append (same v y hy.2)).mono ha (by omega)
    subst s
    rw [Signed.cost_append, Signed.cost_cons] at ls
    have h2 : r.support ⊆ p.support := fun _ h =>
      hs (Walk.support_subset_support_append_right _ _ (r.support_subset_support_cons e h))
    have lq := hl.cost_nonneg q
    have lr := hl.cost_nonneg r
    have he := hl.pos _ _ e
    have tail := ih (I.erase (c v)) (erase_ssubset hi) r (fun z h => hz z (h2 h))
      (by linarith) (fun z h m => mem_erase.mpr
        ⟨fun eq => hr _ h ⟨m, eq.symm⟩, cover z (h2 h) m⟩)
    exact (((first.append (same v w last.2)).append
      (edge ha c e (by linarith))).append tail).mono ha (by omega)

/-- Cut at maximal blocks of cost `d`. The total cost controls the
number of blocks even when many edges have zero hop count. -/
theorem blocks (hl : Lengths G l) (ha : 0 < a) (hd : 0 < d)
    (small : ∀ v w (q : G.Walk v w), Signed.cost l q ≤ d → Route G l c a m v w)
    (p : G.Walk x y) (lp : Signed.cost l p ≤ a) (n : ℕ)
    (bound : Signed.cost l p ≤ (n : ℝ) * d) : Route G l c a ((n + 1) * (m + 2)) x y := by
  induction n generalizing x with
  | zero =>
    simp only [Nat.cast_zero, zero_mul] at bound
    exact (small _ _ p (bound.trans hd.le)).mono ha (by simp)
  | succ n ih =>
    rw [Nat.succ_mul]
    by_cases h : Signed.cost l p ≤ d
    · exact (small _ _ p h).mono ha (by omega)
    obtain ⟨v, w, q, e, r, rfl, lq, he⟩ := split_budget G l hd.le p (lt_of_not_ge h)
    rw [Signed.cost_append, Signed.cost_cons] at lp bound
    rw [Nat.cast_succ] at bound
    have le := hl.pos _ _ e
    have q0 := hl.cost_nonneg q
    have r0 := hl.cost_nonneg r
    have rec' := ih r (by linarith) (by linarith)
    exact (((small _ _ q lq).append (edge ha c e (by linarith))).append rec').mono ha (by omega)

end Route

#print axioms Route.mono
#print axioms Route.append
#print axioms Route.edge
#print axioms Route.enter
#print axioms Route.charge
#print axioms Route.blocks

end GNRS.Steiner
