import Proofs.Combinatorics.GNRSWidthFresh

/-!
# The one- and two-frozen-column inequalities

These are the two estimates of §9.6 conditional on the preparation.
They hold for the totals before division by the slot count. All
earlier operations on the way to the root preserve the bounds by
`Spread.bind`, `Separate.bind`, and the deterministic lift lemmas.
For the one-column case `m` is its mass at the original occurrence,
even when many refreshes have taken place since then.
-/

noncomputable section
open scoped Classical
namespace GNRS.Width
open Assembly Finset

variable {V : Type*} {I : Type} {i j : I} {s : Finset I} {X Y : Set V}
  {P : Trial (I → Law V)} {A B C : I → Law V} {m g : ℝ} {x y : V}

variable [Fintype V] [Fintype I]

/-- A single frozen slot. The bound works against every constant
offset, in particular a column on the independent parent side. -/
theorem one_frozen (center : Centered P i x m)
    (chain : P.All fun B => Chain (B i) (insert x X))
    (target : P.All fun B => Target (B i) X m g) :
    Spread (P.bind (fresh X i)) x (g / 2) := by
  apply (center.bind (fresh_preserves X i i)).spread
  apply Trial.bind_all
  intro j
  apply fresh_all
  intro z hz
  rw [put_here]
  exact hz.rounded (chain j) (target j)

omit [Fintype V] in
/-- Isolate a single slot's contribution. -/
theorem total_put (B : I → Law V) (i : I) (L : Law V) (x : V) :
    total (put B i L) x = L.oneMass x + ∑ j ∈ univ.erase i, (B j).oneMass x := by
  unfold total
  rw [← add_sum_erase _ _ (mem_univ i), put_here]
  congr 1
  exact sum_congr rfl fun j hj => by rw [put_else (mem_erase.mp hj).1]

/-- Two columns in one frozen slot. The two events inside the tested
window yield the stronger constant `g`, before slot normalization. -/
theorem two_frozen (chain : P.All fun B => Chain (B i) (insert x (insert y X)))
    (gap : P.All fun B => Gap (B i) (insert y X) x g) (pos : 0 < g) :
    Separate (P.bind (fresh X i)) x y g := by
  intro t
  rw [Trial.bind_E]
  apply Trial.le
  intro j
  let rest := fun v => ∑ k ∈ univ.erase i, (P.val j k).oneMass v
  have eq (a b u v : ℝ) : |t + (u - v) + (a - b)| = |t + (a + u - (b + v))| := by
    congr 1
    ring
  rw [fresh, Trial.map_E]
  apply (Bucket.pair (gap j) (chain j) pos (t + (rest x - rest y))).trans_eq
  apply Trial.congr
  intro r
  rw [total_put, total_put]
  exact eq _ _ _ _

#print axioms one_frozen
#print axioms total_put
#print axioms two_frozen

end GNRS.Width
