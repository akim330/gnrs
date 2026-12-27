import Proofs.Combinatorics.GNRSRadialLaw

/-!
# A rotation criterion for the rooted contour

At each vertex put the neighbors in a cyclic order and cut the circle
at any point. Two integer circulations have a local intersection sum
obtained by comparing the two ordered incidences in every term. Moving
the cut adds a sum of differences, which vanishes by conservation.

We call the orders flat when the total intersection sum vanishes for
every pair of circulations. This is a combinatorial certificate, with
no topological assumptions. The factor of two in the intersection
of alternating paths is intentional. In particular the argument does
not divide by two or choose an orientation for each undirected edge.
-/

noncomputable section
open scoped Classical
namespace GNRS.Column
open SimpleGraph

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- An oriented integral flow with no net flow at any vertex.
Positive entries count flow moving from the first vertex to the second. -/
structure Circulation (G : SimpleGraph V) (c : V → V → ℤ) : Prop where
  anti : ∀ x y, c x y = - c y x
  support : ∀ x y, ¬ G.Adj x y → c x y = 0
  balance : ∀ x, ∑ y, c x y = 0

namespace Spin

/-- Compare two incidences in the cut order, with zero for a tie. -/
def sign (i j : ℕ) : ℤ := if i < j then 1 else if j < i then -1 else 0

@[simp] lemma sign_self (i : ℕ) : sign i i = 0 := by simp [sign]

lemma sign_lt {i j : ℕ} (lt : i < j) : sign i j = 1 := ite_eq_left lt

lemma sign_gt {i j : ℕ} (lt : j < i) : sign i j = -1 := by
  rw [sign, ite_eq_right lt.not_gt, ite_eq_left lt]

lemma sign_swap (i j : ℕ) : sign i j = -sign j i := by
  rcases lt_trichotomy i j with lt | rfl | gt
  · rw [sign_lt lt, sign_gt lt, neg_neg]
  · simp
  · rw [sign_gt gt, sign_lt gt]

/-- The local intersection term. No ranking restrictions are needed
away from the support of the two rows. -/
def pair (rank : V → ℕ) (c d : V → ℤ) : ℤ :=
  ∑ i, ∑ j, c i * d j * sign (rank i) (rank j)

lemma sub_left (r : V → ℕ) (a b d : V → ℤ) :
    pair r (fun i => a i - b i) d = pair r a d - pair r b d := by
  simp only [pair, sub_mul, Finset.sum_sub_distrib]

lemma sub_right (r : V → ℕ) (a b d : V → ℤ) :
    pair r d (fun i => a i - b i) = pair r d a - pair r d b := by
  simp only [pair, mul_sub, sub_mul, Finset.sum_sub_distrib]

/-- A directed unit of flow through a single incidence. -/
def pulse (x i : V) : ℤ := if i = x then 1 else 0

@[simp] lemma sum_pulse (x : V) : ∑ i, pulse x i = 1 := by simp [pulse]

@[simp] lemma pair_pulse (r : V → ℕ) (x y : V) :
    pair r (pulse x) (pulse y) = sign (r x) (r y) := by
  simp [pair, pulse, ite_mul, mul_ite]

/-- Only the comparisons on the two supports matter. -/
lemma congr {r r' : V → ℕ} {c d : V → ℤ}
    (agree : ∀ i j, c i ≠ 0 → d j ≠ 0 → sign (r i) (r j) = sign (r' i) (r' j)) :
    pair r c d = pair r' c d := by
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hc : c i = 0
  · simp [hc]
  by_cases hd : d j = 0
  · simp [hd]
  rw [agree i j hc hd]

/-- Move the cut immediately before t by sending the earlier ranks
past the entire original range of ranks. -/
def shift (r : V → ℕ) (t : ℕ) (i : V) :=
  if r i < t then r i + Finset.univ.sup r + 1 else r i

private lemma bound (r : V → ℕ) (i : V) : r i ≤ Finset.univ.sup r :=
  Finset.le_sup (f := r) (Finset.mem_univ i)

lemma shift_same {r : V → ℕ} {t : ℕ} {i j : V} (e : shift r t i = shift r t j) :
    r i = r j := by
  have hi := bound r i
  have hj := bound r j
  unfold shift at e
  split_ifs at e <;> omega

lemma shift_first (r : V → ℕ) (i j : V) : shift r (r i) i ≤ shift r (r i) j := by
  have hi := bound r i
  unfold shift
  split_ifs <;> omega

/-- Changing the cut changes each comparison by a difference of two
terms depending on the individual endpoints. -/
lemma sign_shift (r : V → ℕ) (t : ℕ) (i j : V) :
    sign (shift r t i) (shift r t j) =
      sign (r i) (r j) + (if r j < t then 2 else 0) - (if r i < t then 2 else 0) := by
  have hi := bound r i
  have hj := bound r j
  unfold sign shift
  split_ifs <;> omega

/-- Both correction terms disappear by the two conservation laws. -/
theorem pair_shift (r : V → ℕ) (t : ℕ) {c d : V → ℤ}
    (hc : ∑ i, c i = 0) (hd : ∑ i, d i = 0) : pair (shift r t) c d = pair r c d := by
  let u (x : V) : ℤ := if r x < t then 2 else 0
  have term (i j : V) : c i * d j * sign (shift r t i) (shift r t j) =
      c i * d j * sign (r i) (r j) + c i * (d j * u j) - (c i * u i) * d j := by
    rw [sign_shift]
    unfold u
    ring
  unfold pair
  simp only [term, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp_rw [← Finset.mul_sum, hd, mul_zero, Finset.sum_const_zero, ← Finset.sum_mul, hc]
  ring

end Spin

/-- Cyclic neighbor orders with vanishing total intersection. The
rank is constrained only at neighbors of the specified vertex. -/
structure Rotation (G : SimpleGraph V) where
  rank : V → V → ℕ
  inj : ∀ v, Set.InjOn (rank v) (G.neighborSet v)
  flat : ∀ c d, Circulation G c → Circulation G d →
    ∑ v, Spin.pair (rank v) (c v) (d v) = 0

namespace Rotation
variable (D : Rotation G)

/-- Choose all the cuts independently, for example at the incidences
pointing to the parent in a specified tree. -/
def shift (t : V → ℕ) : Rotation G where
  rank v := Spin.shift (D.rank v) (t v)
  inj v := fun _ ha _ hb e => D.inj v ha hb (Spin.shift_same e)
  flat c d hc hd := by
    refine Eq.trans (Finset.sum_congr rfl ?_) (D.flat c d hc hd)
    intro v _
    exact Spin.pair_shift _ _ (hc.balance v) (hd.balance v)

lemma first (f : V → V) (v w : V) :
    (D.shift (fun x => D.rank x (f x))).rank v (f v) ≤
      (D.shift (fun x => D.rank x (f x))).rank v w :=
  Spin.shift_first _ _ _

end Rotation

#print axioms Spin.sign_self
#print axioms Spin.sign_lt
#print axioms Spin.sign_gt
#print axioms Spin.sign_swap
#print axioms Spin.sub_left
#print axioms Spin.sub_right
#print axioms Spin.sum_pulse
#print axioms Spin.pair_pulse
#print axioms Spin.congr
#print axioms Spin.bound
#print axioms Spin.shift_same
#print axioms Spin.shift_first
#print axioms Spin.sign_shift
#print axioms Spin.pair_shift
#print axioms Rotation.shift
#print axioms Rotation.first

end GNRS.Column
