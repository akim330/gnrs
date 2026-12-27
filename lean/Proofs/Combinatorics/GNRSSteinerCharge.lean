import Proofs.Combinatorics.GNRSSteinerWalk

/-!
# Charging distinct clusters and maximal blocks

For a short replacement walk we charge the number of distinct clusters
encountered, even if the walk switches between them many times. The
argument applies both to the number of rounds before a vertex receives
its label and to distances between final labels. The second estimate
pays for blocks out of their total cost including the leaving edge.
-/

noncomputable section
open scoped Classical
namespace GNRS.Steiner
open SimpleGraph Problem Finset

variable {V : Type*} {G : SimpleGraph V} {l : V → V → ℝ} {x y : V}
  {Z A : Set V} {u : V → ℝ} {B E R : ℝ}

/-- The entrance to the marked set `A` costs at most one unmarked
block and one edge. The returned suffix starts at that entrance. -/
theorem entrance (hl : Lengths G l) (hB : 0 ≤ B) (hE : 0 ≤ E)
    (edges : ∀ v ∈ Z, ∀ w ∈ Z, G.Adj v w → l v w ≤ R → u v ≤ u w + E)
    (gaps : ∀ v w (p : G.Walk v w), Inside Z p → Signed.cost l p ≤ R →
      Inside Aᶜ p → u v ≤ u w + B)
    (p : G.Walk x y) (hz : Inside Z p) (hp : Signed.cost l p ≤ R) :
    u x ≤ u y + B ∨ ∃ (b : V) (r : G.Walk b y), b ∈ A ∧ r.support ⊆ p.support ∧
      Signed.cost l r ≤ R ∧ u x ≤ u b + B + E := by
  by_cases hx : x ∈ A
  · exact .inr ⟨x, p, hx, fun _ h => h, hp, by linarith⟩
  rcases first_exit Aᶜ p hx with h | ⟨a, b, q, e, r, rfl, hq, hb⟩
  · exact .inl (gaps _ _ p hz hp h)
  rw [Signed.cost_append, Signed.cost_cons] at hp
  have lq := hl.cost_nonneg q
  have lr := hl.cost_nonneg r
  have le := hl.pos _ _ e
  have h1 : q.support ⊆ (q.append (.cons e r)).support :=
    Walk.support_subset_support_append_left _ _
  have h2 : r.support ⊆ (q.append (.cons e r)).support :=
    fun _ h => Walk.support_subset_support_append_right _ _ (r.support_subset_support_cons e h)
  have hb' := gaps _ _ q (fun z h => hz z (h1 h)) (by linarith) hq
  have he := edges _ (hz _ (h1 q.end_mem_support)) _ (hz _ (h2 r.start_mem_support)) e
    (by linarith)
  exact .inr ⟨b, r, by simpa using hb, h2, by linarith, by linarith⟩

/-- Charge each distinct marked cluster once. The potential is constant
on marked vertices with equal cluster names. Unmarked gaps need only
have bounded potential change along walks in the ambient set `Z`. -/
theorem charge_clusters (hl : Lengths G l) (hB : 0 ≤ B) (hE : 0 ≤ E)
    (edges : ∀ v ∈ Z, ∀ w ∈ Z, G.Adj v w → l v w ≤ R → u v ≤ u w + E)
    (gaps : ∀ v w (p : G.Walk v w), Inside Z p → Signed.cost l p ≤ R →
      Inside Aᶜ p → u v ≤ u w + B)
    (c : V → V) (same : ∀ v ∈ Z, v ∈ A → ∀ w ∈ Z, w ∈ A → c v = c w → u v = u w)
    (p : G.Walk x y) (hz : Inside Z p) (hp : Signed.cost l p ≤ R)
    (I : Finset V) (cover : ∀ z ∈ p.support, z ∈ A → c z ∈ I) :
    u x ≤ u y + B + I.card * (B + 2 * E) := by
  induction I using Finset.strongInductionOn generalizing x with
  | _ I ih =>
    rcases entrance hl hB hE edges gaps p hz hp with h | ⟨v, s, hv, hs, ls, hv'⟩
    · exact h.trans (le_add_of_nonneg_right (by positivity))
    have hi := cover _ (hs s.start_mem_support) hv
    have hc : ((I.erase (c v)).card : ℝ) + 1 = I.card := by
      exact_mod_cast card_erase_add_one hi
    have hsame := same v (hz _ (hs s.start_mem_support)) hv
    rcases last_visit {w | w ∈ A ∧ c v = c w} s ⟨hv, rfl⟩ with hy |
      ⟨a, b, q, e, r, H, ha, hr⟩
    · have he := hsame y (hz _ p.end_mem_support) hy.1 hy.2
      have h0 : 0 ≤ ((I.erase (c v)).card : ℝ) * (B + 2 * E) := by positivity
      rw [← hc]
      linarith
    subst s
    rw [Signed.cost_append, Signed.cost_cons] at ls
    have h1 : a ∈ p.support := hs (Walk.support_subset_support_append_left _ _ q.end_mem_support)
    have h2 : r.support ⊆ p.support := fun _ h =>
      hs (Walk.support_subset_support_append_right _ _ (r.support_subset_support_cons e h))
    have lq := hl.cost_nonneg q
    have lr := hl.cost_nonneg r
    have le := hl.pos _ _ e
    have he := hsame a (hz _ h1) ha.1 ha.2
    have hb := edges _ (hz _ h1) _ (hz _ (h2 r.start_mem_support)) e (by linarith)
    have hrec := ih (I.erase (c v)) (erase_ssubset hi) r (fun z h => hz z (h2 h))
      (by linarith) (fun z h m => mem_erase.mpr
        ⟨fun eq => hr _ h ⟨m, eq.symm⟩, cover z (h2 h) m⟩)
    rw [← hc]
    linarith

/-- Starting with the allowance `a x`, keep each maximal block and
its leaving edge together. This convention also handles zero budgets,
a final singleton, and individual edges longer than the whole budget. -/
theorem charge_blocks (l : V → V → ℝ) (a : V → ℝ)
    (ha : ∀ x ∈ Z, 0 ≤ a x)
    (last : ∀ x (p : G.Walk x y), Inside Z p → Signed.cost l p ≤ a x →
      u x ≤ u y + E * Signed.cost l p + B)
    (step : ∀ x v w (p : G.Walk x v), Inside Z p → w ∈ Z → G.Adj v w →
      Signed.cost l p ≤ a x → a x < Signed.cost l p + l v w →
      u x ≤ u w + E * (Signed.cost l p + l v w))
    (p : G.Walk x y) (hz : Inside Z p) : u x ≤ u y + E * Signed.cost l p + B := by
  suffices ∀ n, p.length ≤ n → u x ≤ u y + E * Signed.cost l p + B from
    this p.length le_rfl
  intro n
  induction n using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    intro hn
    by_cases hp : Signed.cost l p ≤ a x
    · exact last _ p hz hp
    obtain ⟨v, w, q, e, r, rfl, hq, he⟩ :=
      split_budget G l (ha _ (hz _ p.start_mem_support)) p (lt_of_not_ge hp)
    have h1 : Inside Z q :=
      fun z h => hz z (Walk.support_subset_support_append_left _ _ h)
    have h2 : Inside Z r := fun z h =>
      hz z (Walk.support_subset_support_append_right _ _ (r.support_subset_support_cons e h))
    have hsmall := step _ _ _ q h1 (h2 _ r.start_mem_support) e hq he
    rw [Walk.length_append, Walk.length_cons] at hn
    have hrec := ih r.length (by omega) r h2 le_rfl
    rw [Signed.cost_append, Signed.cost_cons]
    linarith only [hsmall, hrec]

#print axioms entrance
#print axioms charge_clusters
#print axioms charge_blocks

end GNRS.Steiner
