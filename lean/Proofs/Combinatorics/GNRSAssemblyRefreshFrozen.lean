import Proofs.Combinatorics.GNRSAssemblyRefreshSample

/-!
# Frozen thresholds in the simultaneous tree law

Fix a vertex on the parent side of a tested station. Pull back the
terminal disagreement along the chain of bags, keeping that bit as a
parameter. At an untouched index this operation is interval averaging.
At the tested station the index itself could change. Drop all other
indices *after* its first redraw and charge the smaller of the two
prediction errors to the outgoing marginal. This proves `lem:refresh`
for the actual global law, including tests at immediate retirement.
-/

noncomputable section
namespace GNRS.Assembly.Refresh
open SimpleGraph Finset
open scoped Classical

variable {g : Grid} {n m : ℕ}

/-- Error of predicting a Bernoulli variable of mean q by b. -/
def loss (b : Bool) (q : ℝ) := if b then 1 - q else q

/-- The branch test is nonnegative everywhere. At the tested index p
it is exactly the error for the specified backwards mean q. -/
structure Predicts (p : Fin m) (q : ℝ → ℝ) (H : Bool → g.State m → ℝ) : Prop where
  nonneg : ∀ b s, 0 ≤ H b s
  atSlot : ∀ b (u : g.atoms), H b (p,u) = loss b (q u)

namespace Predicts
variable {p : Fin m} {q : ℝ → ℝ} {H : Bool → g.State m → ℝ}

/-- A terminal bit is a deterministic prediction problem. -/
lemma terminal {V : Type*} (f : Fin m → V → ℝ) (z : V) :
    Predicts (g := g) p (bit (f p z)) (fun b a => errorBit b (g.label f a z)) := by
  refine ⟨fun _ _ => errorBit_nonneg .., ?_⟩
  intro b u
  cases b <;> by_cases hu : u.val < f p z <;> simp [Grid.label, bit, loss, errorBit, hu]

/-- A refresh applies the same interval averaging to both possible
parent bits, because the transition has row sum one. -/
lemma interval (ok : Predicts p q H) (P : Fin m → Finset ℝ) :
    Predicts p (g.average (P p) q) (fun b => (g.interval P).act (H b)) := by
  refine ⟨fun b => (g.interval P).nonneg (ok.nonneg b), ?_⟩
  intro b t
  rw [g.interval_act P (H b) p (fun u => loss b (q u)) (ok.atSlot b) t]
  cases b
  · rfl
  · change g.average (P p) (fun u => 1 - q u) t = 1 - g.average (P p) q t
    simp only [Grid.average, mul_sub, mul_one, sum_sub_distrib]
    rw [draw_sum (tag := pattern (P p)) (mass_pos g.pos t.property)]

/-- A first redraw that leaves the slot untouched has no effect on
the test at p. -/
lemma fixed (ok : Predicts p q H) (B : Kernel (g.weight m))
    (off : ∀ u : g.atoms, ∀ f, B.act f (p,u) = f (p,u)) :
    Predicts p q (fun b => B.act (H b)) := by
  refine ⟨fun b => B.nonneg (ok.nonneg b), ?_⟩
  exact fun b u => (off u (H b)).trans (ok.atSlot b u)

end Predicts

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {T : Decomposition G n}
  {F : Fin (n+1) → Fin m → V → ℝ} {S : Fin (n+1) → Finset (Fin m)}

namespace Sample
variable (A : Sample T g F S) {i j : Fin (n+1)}

/-- A later step can be pulled back through the full kernel because
the signed slot was excluded from that update. -/
lemma fixed_step {a : Fin (n+1)} (ne : a ≠ 0) {p : Fin m} (off : p ∉ S a)
    {q : ℝ → ℝ} {H : Bool → g.State m → ℝ} (ok : Predicts p q H) :
    Predicts p (g.average (cuts T F a p) q)
      (fun b => (transitions T g F A.update a).act (H b)) := by
  have h := (ok.interval (cuts T F a)).fixed (A.update a)
    (fun u => (A.first a ne).off (p,u) off)
  have he (b : Bool) : (transitions T g F A.update a).act (H b) =
      (A.update a).act ((g.interval (cuts T F a)).act (H b)) :=
    funext fun s => Kernel.chain_act ..
  simp_rw [he]
  exact h

/-- At every intermediate station the same joint cost is represented
by a nonnegative test with a column of backwards prediction errors.
No conditioning on the success of any earlier comparison occurs. -/
theorem continuation (C : T.Chain i) {t u : ℕ} (tu : t ≤ u) (ud : u ≤ C.depth)
    (out : ¬ T.Below j (C.node t)) {y z : V} (hy : y ∈ T.bag j) (hz : z ∈ T.bag (C.node u))
    (p : Fin m) (off : ∀ a, t < a → a ≤ u → p ∉ S (C.node a)) :
    ∃ (H : Bool → g.State m → ℝ) (L : List (Finset ℝ)),
      A.law.cost y z = A.joint j y (C.node t) H ∧
      Predicts p (g.backwards L (F (C.node t) p z)) H := by
  refine Nat.decreasingInduction' (motive := fun a =>
    ∃ (H : Bool → g.State m → ℝ) (L : List (Finset ℝ)),
      A.law.cost y z = A.joint j y (C.node a) H ∧
      Predicts p (g.backwards L (F (C.node a) p z)) H) ?_ tu
    ⟨_, [], A.joint_cost hy hz, Predicts.terminal (F (C.node u)) z⟩
  · intro a au ta ih
    obtain ⟨H,L,eq,ok⟩ := ih
    obtain ⟨ne,par⟩ := C.step a (au.trans_le ud)
    have outside : ¬ T.Below j (C.node (a+1)) := fun h =>
      out (h.trans (C.below (by omega) (by omega)))
    have free := off (a+1) (by omega) au
    have same := A.unchanged (C.node (a+1)) ne p free
    rw [par] at same
    refine ⟨fun b => (transitions T g F A.update (C.node (a+1))).act (H b),
      cuts T F (C.node (a+1)) p :: L, ?_, ?_⟩
    · rw [eq, A.pull outside, par]
    · rw [← same]
      exact A.fixed_step ne free ok

/-- At the station being tested, discard all indices but p, and on p
retain only the cost that both possible parent bits must pay. The first
redraw itself may update p at this station. -/
lemma charge_column {a : Fin (n+1)} (out : ¬ T.Below j a) (y : V)
    {p : Fin m} {q : ℝ → ℝ} {H : Bool → g.State m → ℝ}
    (ok : Predicts p q (fun b => (g.interval (cuts T F a)).act (H b))) :
    ∑ t ∈ g.atoms, g.w t * min (q t) (1 - q t) ≤ A.joint j y a H := by
  let score (s : g.State m) := if s.1 = p then min (q s.2) (1 - q s.2) else 0
  have low (b : Bool) (s : g.State m) : score s ≤ (g.interval (cuts T F a)).act (H b) s := by
    obtain ⟨i,t⟩ := s
    by_cases he : i = p
    · subst i
      simp only [score, ite_true]
      rw [ok.atSlot b t]
      cases b
      · exact min_le_left ..
      · exact min_le_right ..
    · simpa only [score, ite_eq_right he] using ok.nonneg b (i,t)
  refine le_trans ?_ (A.charge out y H score low)
  rw [Fintype.sum_prod_type, sum_comm]
  simp only [score, Grid.weight, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
  exact (sum_coe_sort g.atoms (fun t => g.w t * min (q t) (1 - q t))).symm.le

/-- The bound in `lem:refresh` before dividing by the two signs and m
slots. All chains and eligible intervals refer to the same law. -/
theorem frozen (C : T.Chain i) {t u : ℕ} (tu : t ≤ u) (ud : u ≤ C.depth)
    (out : ¬ T.Below j (C.node t)) {y z : V} (hy : y ∈ T.bag j) (hz : z ∈ T.bag (C.node u))
    (p : Fin m) (off : ∀ a, t < a → a ≤ u → p ∉ S (C.node a)) :
    ∃ b ∈ insert (-g.M) (insert g.M (cuts T F (C.node t) p)),
      |F (C.node t) p z - b| ≤ A.law.cost y z := by
  obtain ⟨H,L,eq,ok⟩ := A.continuation C tu ud out hy hz p off
  have exactAt : ∀ b ∈ cuts T F (C.node t) p, g.Realizes b := by
    intro b hb
    obtain ⟨x, _, rfl⟩ := mem_image.mp hb
    exact A.exactAt _ _ _
  obtain ⟨b,hb,low⟩ := frozen_threshold g _ L (A.exactAt (C.node t) p z) exactAt
  refine ⟨b, hb, low.trans ?_⟩
  rw [eq]
  exact A.charge_column out y (ok.interval (cuts T F (C.node t)))

#print axioms Predicts.terminal
#print axioms Predicts.interval
#print axioms Predicts.fixed
#print axioms fixed_step
#print axioms continuation
#print axioms charge_column
#print axioms frozen

end Sample
end GNRS.Assembly.Refresh
