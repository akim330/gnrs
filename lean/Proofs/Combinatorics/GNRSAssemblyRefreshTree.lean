import Proofs.Combinatorics.GNRSAssemblyMetric

/-!
# Sampling finite transition matrices on a tree of pieces

The separator construction in §8 of `Papers/gnrs-article.tex` needs the
joint law of a bit outside a subtree and an observation inside it. Use a
finite transition matrix at each nonroot node and attach nodes in their
given parent-before-child order. To evaluate a pair across two bags, the
attachment must preserve the conditional expectation for
*every* parent-side occurrence, including ones sampled later on another
branch. All measures here are finite and unnormalized.
-/

noncomputable section
namespace GNRS.Assembly.Refresh
open SimpleGraph Finset

variable {σ : Type} [Fintype σ] {w : σ → ℝ}

/-- A finite transition preserving the chosen weights. Nonnegativity
of the weights themselves will be used for the initial draw. -/
structure Kernel (w : σ → ℝ) where
  /-- Row indexed by the incoming state, column by the outgoing state. -/
  p : σ → σ → ℝ
  pos : ∀ a b, 0 ≤ p a b
  total : ∀ a, ∑ b, p a b = 1
  keep : ∀ b, ∑ a, w a * p a b = w b

namespace Kernel
variable (K : Kernel w)

/-- Conditional expectation of a test of the new state. -/
def act (f : σ → ℝ) (a : σ) : ℝ := ∑ b, K.p a b * f b

lemma mono {f g : σ → ℝ} (le : ∀ b, f b ≤ g b) (a : σ) : K.act f a ≤ K.act g a :=
  sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (le b) (K.pos a b)

lemma nonneg {f : σ → ℝ} (hf : ∀ b, 0 ≤ f b) (a : σ) : 0 ≤ K.act f a :=
  sum_nonneg fun b _ => mul_nonneg (K.pos a b) (hf b)

/-- Averaging a conditional expectation recovers the original integral. -/
lemma integral (f : σ → ℝ) : ∑ a, w a * K.act f a = ∑ b, w b * f b := by
  simp only [act, mul_sum, ← mul_assoc]
  rw [sum_comm]
  exact sum_congr rfl fun b _ => by rw [← sum_mul, K.keep]

/-- Perform K followed by L. -/
def chain (L : Kernel w) : Kernel w where
  p a c := ∑ b, K.p a b * L.p b c
  pos a c := sum_nonneg fun b _ => mul_nonneg (K.pos a b) (L.pos b c)
  total a := by rw [sum_comm]; simp only [← mul_sum, L.total, mul_one, K.total]
  keep c := (K.integral (fun b => L.p b c)).trans (L.keep c)

lemma chain_act (L : Kernel w) (f : σ → ℝ) (a : σ) :
    (K.chain L).act f a = K.act (L.act f) a := by
  simp only [act, chain, sum_mul, mul_assoc, mul_sum]
  rw [sum_comm]

/-- Tests on two independent draws from the same parent may be
integrated in either order. -/
lemma commute (L : Kernel w) (F : σ → σ → ℝ) (a c : σ) :
    K.act (fun b => L.act (F b) c) a =
    L.act (fun d => K.act (fun b => F b d) a) c := by
  simp only [act, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm ..

end Kernel

/-- A joint finite measure on states at nodes. At a partial stage,
entries at nodes not yet installed can be arbitrary. -/
structure Joint (n : ℕ) (σ : Type) where
  /-- A finite realization of the histories. -/
  Ω : Type
  finite : Fintype Ω
  /-- Unnormalized weight of a history. -/
  mass : Ω → ℝ
  pos : ∀ r, 0 ≤ mass r
  /-- Simultaneous assignment of one state per node. -/
  state : Ω → Fin (n+1) → σ

attribute [instance] Joint.finite

namespace Joint
variable {V : Type*} {G : SimpleGraph V} {n : ℕ} {T : Decomposition G n}
  {K : Fin (n+1) → Kernel w} {R : Joint n σ}

/-- Expectations of tests of whole histories. -/
def avg (R : Joint n σ) (f : R.Ω → ℝ) : ℝ := ∑ r, R.mass r * f r

omit [Fintype σ] in
lemma mono (R : Joint n σ) {f g : R.Ω → ℝ} (le : ∀ r, f r ≤ g r) :
    R.avg f ≤ R.avg g :=
  sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (le r) (R.pos r)

/-- Integrate out the state at i against its transition, retaining
the state at an arbitrary node j outside the subtree below i. -/
def Across (R : Joint n σ) (T : Decomposition G n) (K : Fin (n+1) → Kernel w)
    (i j : Fin (n+1)) : Prop :=
  ∀ F : σ → σ → ℝ, R.avg (fun r => F (R.state r j) (R.state r i)) =
    R.avg (fun r => (K i).act (F (R.state r j)) (R.state r (T.parent i)))

/-- All properties on the nodes with indices at most b. -/
structure Realizes (R : Joint n σ) (T : Decomposition G n)
    (K : Fin (n+1) → Kernel w) (b : ℕ) : Prop where
  /-- The complete state marginal, including the threshold. -/
  marginal : ∀ i : Fin (n+1), i.val ≤ b → ∀ f : σ → ℝ,
    R.avg (fun r => f (R.state r i)) = ∑ a, w a * f a
  /-- Histories of positive mass follow legal transitions. -/
  legal : ∀ i : Fin (n+1), i.val ≤ b → i ≠ 0 → ∀ r, 0 < R.mass r →
    (K i).p (R.state r (T.parent i)) (R.state r i) ≠ 0
  /-- Every pair of installed nodes across an edge obeys the
  conditional averaging formula for that edge. -/
  across : ∀ i j : Fin (n+1), i.val ≤ b → j.val ≤ b → ¬ T.Below j i → R.Across T K i j

/-- Append one independent draw conditional on the parent's state. -/
private def append (R : Joint n σ) (i a : Fin (n+1)) (B : Kernel w) : Joint n σ where
  Ω := R.Ω × σ
  finite := inferInstance
  mass r := R.mass r.1 * B.p (R.state r.1 a) r.2
  pos r := mul_nonneg (R.pos r.1) (B.pos _ _)
  state r j := if j = i then r.2 else R.state r.1 j

variable {i a : Fin (n+1)} {B : Kernel w}

private lemma append_avg (f : R.Ω → σ → ℝ) :
    (R.append i a B).avg (fun r => f r.1 r.2) =
      R.avg (fun r => B.act (f r) (R.state r a)) := by
  simp only [avg, append, Kernel.act, mul_sum, mul_assoc]
  erw [Fintype.sum_prod_type]

private lemma append_old (f : R.Ω → ℝ) :
    (R.append i a B).avg (fun r => f r.1) = R.avg f := by
  rw [append_avg (fun r _ => f r)]
  simp only [Kernel.act, ← sum_mul, B.total, one_mul]

/-- When adding i, old nodes outside its subtree are already present
and their joint law is preserved by summing the new row. -/
private lemma across_new {j : Fin (n+1)} (hi : i ≠ 0) (hj : j < i) :
    (R.append i (T.parent i) (K i)).Across T K i j := by
  intro F
  have hp := T.earlier i hi
  change (R.append i (T.parent i) (K i)).avg (fun r =>
    F (if j = i then r.2 else R.state r.1 j) (if i = i then r.2 else R.state r.1 i)) = _
  simp only [ite_eq_right hj.ne, ite_true]
  rw [append_avg (fun r s => F (R.state r j) s)]
  symm
  change (R.append i (T.parent i) (K i)).avg (fun r =>
    (K i).act (F (if j = i then r.2 else R.state r.1 j))
      (if T.parent i = i then r.2 else R.state r.1 (T.parent i))) = _
  simp only [ite_eq_right hj.ne, ite_eq_right hp.ne]
  rw [append_old (fun r => (K i).act (F (R.state r j)) (R.state r (T.parent i)))]

/-- If the new node i lies outside an earlier node u, its parent is
also outside u. Commute the two integrations to transfer the earlier
identity from the parent of i to i itself. -/
private lemma across_later {u : Fin (n+1)} (hu : u < i) (ne : u ≠ 0)
    (old : R.Across T K u (T.parent i)) :
    (R.append i (T.parent i) (K i)).Across T K u i := by
  intro F
  have hp := (T.earlier u ne).trans hu
  let Q := R.append i (T.parent i) (K i)
  change Q.avg (fun r => F (if i = i then r.2 else R.state r.1 i)
    (if u = i then r.2 else R.state r.1 u)) =
    Q.avg (fun r => (K u).act (F (if i = i then r.2 else R.state r.1 i))
      (if T.parent u = i then r.2 else R.state r.1 (T.parent u)))
  simp only [ite_true, ite_eq_right hu.ne, ite_eq_right hp.ne]
  unfold Q
  rw [append_avg (fun r s => F s (R.state r u)),
    append_avg (fun r s => (K u).act (F s) (R.state r (T.parent u))),
    old (fun c d => (K i).act (fun s => F s d) c)]
  exact sum_congr rfl fun r _ => congrArg (R.mass r * ·)
    ((K i).commute (K u) F (R.state r (T.parent i)) (R.state r (T.parent u))).symm

private lemma state_old {j : Fin (n+1)} (hj : j < i) (r : (R.append i a B).Ω) :
    (R.append i a B).state r j = R.state r.1 j := ite_eq_right hj.ne

private lemma state_new (r : (R.append i a B).Ω) :
    (R.append i a B).state r i = r.2 := ite_eq_left rfl

/-- Attach one more node without disturbing existing identities. -/
private lemma extend {d : ℕ} (old : R.Realizes T K d) (hi : i.val = d+1) :
    (R.append i (T.parent i) (K i)).Realizes T K (d+1) := by
  have ne : i ≠ 0 := by intro e; rw [e] at hi; simp at hi
  have hp := T.earlier i ne
  have prev {j : Fin (n+1)} (hj : j < i) : j.val ≤ d := by
    change j.val < i.val at hj
    omega
  constructor
  · intro j hj f
    rcases (show j ≤ i by change j.val ≤ i.val; omega).eq_or_lt with eq | lt
    · subst j
      simp_rw [state_new]
      rw [append_avg (fun _ : R.Ω => f), old.marginal _ (prev hp), (K i).integral]
    · simp_rw [state_old lt]
      rw [append_old (fun r => f (R.state r j)), old.marginal _ (prev lt)]
  · intro j hj nj r hr
    change 0 < R.mass r.1 * (K i).p (R.state r.1 (T.parent i)) r.2 at hr
    rcases (show j ≤ i by change j.val ≤ i.val; omega).eq_or_lt with eq | lt
    · subst j
      rw [state_new, state_old hp]
      exact (pos_of_mul_pos_right hr (R.pos r.1)).ne'
    · rw [state_old lt, state_old ((T.earlier j nj).trans lt)]
      exact old.legal _ (prev lt) nj r.1 (pos_of_mul_pos_left hr ((K i).pos _ _))
  · intro u j hu hj out
    have nu : u ≠ 0 := by rintro rfl; exact out (T.below_root j)
    rcases (show u ≤ i by change u.val ≤ i.val; omega).eq_or_lt with eq | lt
    · subst u
      exact across_new ne ((show j ≤ i by change j.val ≤ i.val; omega).lt_of_ne
        (by rintro rfl; exact out .refl))
    rcases (show j ≤ i by change j.val ≤ i.val; omega).eq_or_lt with eq | ltj
    · subst j
      have outside : ¬ T.Below (T.parent i) u := fun e =>
        out (.head ⟨ne,rfl⟩ e)
      exact across_later lt nu (old.across _ _ (prev lt) (prev hp) outside)
    · intro F
      simp_rw [state_old ltj, state_old lt, state_old ((T.earlier u nu).trans lt)]
      rw [append_old (fun r => F (R.state r j) (R.state r u)),
        append_old (fun r => (K u).act (F (R.state r j)) (R.state r (T.parent u)))]
      exact old.across _ _ (prev lt) (prev ltj) out F

/-- One finite measure supplies all conditional identities, with
no restriction on the ordering of siblings or on the depth. -/
theorem exists_joint (T : Decomposition G n) (K : Fin (n+1) → Kernel w)
    (hw : ∀ a, 0 ≤ w a) : ∃ R : Joint n σ, R.Realizes T K n := by
  suffices ∀ d ≤ n, ∃ R : Joint n σ, R.Realizes T K d from this n le_rfl
  intro d hd
  induction d with
  | zero =>
    let R : Joint n σ := ⟨σ, inferInstance, w, hw, fun a _ => a⟩
    refine ⟨R, fun _ _ _ => rfl, ?_, ?_⟩
    · intro i hi ne
      exact (ne (Fin.ext (Nat.eq_zero_of_le_zero hi))).elim
    · intro i j hi _ out
      have hz : i = 0 := Fin.ext (Nat.eq_zero_of_le_zero hi)
      subst i
      exact (out (T.below_root j)).elim
  | succ d ih =>
    obtain ⟨R,old⟩ := ih (by omega)
    exact ⟨_, extend (i := ⟨d+1, by omega⟩) old rfl⟩

#print axioms Kernel.mono
#print axioms Kernel.nonneg
#print axioms Kernel.integral
#print axioms Kernel.chain
#print axioms Kernel.chain_act
#print axioms Kernel.commute
#print axioms mono
#print axioms exists_joint

end Joint
end GNRS.Assembly.Refresh
