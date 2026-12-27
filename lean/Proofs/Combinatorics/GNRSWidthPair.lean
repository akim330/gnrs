import Proofs.Combinatorics.GNRSWidthRounding

/-!
# Two frozen columns at a launch

The extra level of the second column narrows the window around
the first. Both sides have mass at least `g` in one actual draw
bucket, and the second bit is fixed on that window. Conditional
on all other draws, the difference therefore takes two values
one bucket length apart, each with probability at least `g` divided
by that length. The estimate works for every additive offset
and handles equal or distinct original station intervals together.
-/

noncomputable section
open scoped Classical
namespace GNRS.Width
open Assembly Finset

variable {V : Type*} {L N : Law V} {X Y : Set V} {x y : V} {g : ℝ}

/-- Conditional lower bounds uniform in the other draws average unchanged. -/
theorem Trial.independent_le {I : Type} [Fintype I] [DecidableEq I] {α : Type*}
    (P : I → Trial α) (i : I) (f : (I → α) → ℝ)
    (h : ∀ z, g ≤ (P i).E (fun r => f (Function.update z i r))) :
    g ≤ (Trial.independent P).E f := by
  rw [Trial.refresh P i f]
  apply Trial.le
  intro j
  apply (h ((Trial.independent P).val j)).trans_eq
  apply Trial.congr
  intro r
  apply congrArg f
  funext u
  unfold Function.update
  split <;> rfl

namespace Bucket

/-- A single bucket's contribution to a column integral. -/
def part (L : Law V) (X : Set V) (k : Key L X) (x : V) (i : L.Ω) : ℝ :=
  if L.bit i x = true then mass L X k else 0

/-- Isolate the only coordinate whose draw is being changed. -/
theorem update_mass (L : Law V) (X : Set V) (k : Key L X) (z : Key L X → L.Ω)
    (x : V) (i : L.Ω) :
    (copy L X (Function.update z k i)).oneMass x =
      part L X k x i + ∑ j ∈ univ.erase k, part L X j x (z j) := by
  change (∑ j, part L X j x (Function.update z k i j)) = _
  rw [← add_sum_erase _ _ (mem_univ k), Function.update_self]
  congr 1
  exact sum_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]

/-- Lower bound for the conditional absolute gap. Rows outside the
tested window contribute nonnegatively and can be discarded. -/
theorem conditional (hy : y ∈ Y) (k : Key L X)
    (large : ∀ b : Bool, g ≤ ∑ i ∈ rows L X k, slice L Y x b i)
    (hg : 0 ≤ g) (t : ℝ) :
    g ≤ (draw L X k).E (fun i => |t + (part L X k x i - part L X k y i)|) := by
  let c := if L.oneMass x < L.oneMass y then mass L X k else 0
  let a := t - c
  have lower (i : L.Ω) : slice L Y x true i * |a + mass L X k| + slice L Y x false i * |a| ≤
      L.w i * |t + (part L X k x i - part L X k y i)| := by
    by_cases win : Window L Y x i
    · have eq : part L X k y i = c := by simp only [part, c, win y hy]
      rw [eq]
      cases b : L.bit i x
      · simp [slice, win, b, part, a, sub_eq_add_neg]
      · have e : t + (mass L X k - c) = a + mass L X k := by unfold a; ring
        simp [slice, win, b, part, e]
    · simpa [slice, win] using
        mul_nonneg (L.pos i) (abs_nonneg (t + (part L X k x i - part L X k y i)))
  apply le_of_mul_le_mul_left _ (pos L X k)
  rw [draw_integral]
  apply le_trans _ (sum_le_sum (s := rows L X k) (fun i _ => lower i))
  rw [sum_add_distrib, ← sum_mul, ← sum_mul]
  apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_right (large true) (abs_nonneg _))
    (mul_le_mul_of_nonneg_right (large false) (abs_nonneg _)))
  rw [mul_comm, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ hg
  linarith only [le_abs_self (a + mass L X k), neg_le_abs a]

/-- Fix every interval draw except the selected one. -/
theorem vary (k : Key L X) (z : Key L X → L.Ω)
    (large : ∀ b : Bool, g ≤ ∑ i ∈ rows L X k, slice L (insert y X) x b i)
    (hg : 0 ≤ g) (t : ℝ) :
    g ≤ (draw L X k).E (fun r => |t +
      ((copy L X (Function.update z k r)).oneMass x -
        (copy L X (Function.update z k r)).oneMass y)|) := by
  let rest := fun v => ∑ i ∈ univ.erase k, part L X i v (z i)
  have eq (a b u v : ℝ) : |t + (u - v) + (a - b)| = |t + (a + u - (b + v))| := by
    congr 1
    ring
  apply (conditional (Set.mem_insert y X) k large hg (t + (rest x - rest y))).trans_eq
  apply Trial.congr
  intro i
  rw [update_mass, update_mass]
  exact eq _ _ _ _

/-- Resampling yields a lower bound uniform in the other slots and
the other intervals. No factor of two is lost at this step. -/
theorem pair [Fintype V] (gap : Gap L (insert y X) x g)
    (ch : Chain L (insert x (insert y X))) (hg : 0 < g) (t : ℝ) :
    g ≤ (resample L X).E (fun N => |t + (N.oneMass x - N.oneMass y)|) := by
  obtain ⟨k, large⟩ := gap.bucket ch hg (Set.subset_insert y X)
  let F := fun z => |t + ((copy L X z).oneMass x - (copy L X z).oneMass y)|
  change g ≤ (Trial.independent (draw L X)).E F
  exact Trial.independent_le (draw L X) k F (fun z => vary k z large hg.le t)

#print axioms Trial.independent_le
#print axioms update_mass
#print axioms conditional
#print axioms vary
#print axioms pair

end Bucket
end GNRS.Width
