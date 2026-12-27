import Proofs.Combinatorics.GNRSColumnGeometryLayout

/-!
# Restoring parallel incidences at the split vertex

In the order around the merged vertex the first and second families
are consecutive, except for a possible shared pivot at the cut.
The pivot is first in the first family and last in the second.

The comparison between two different families depends only on whether
the second incidence is the pivot, except at coinciding neighbors.
Separating those ties leaves one signed determinant per common neighbor.
The terms due to moving the cut cancel the products of total fluxes.
-/

noncomputable section
open scoped Classical
namespace GNRS.Column.Fold
open SimpleGraph Spin

variable {V : Type*} [Fintype V] {G : SimpleGraph V}
  {x y i j p : V} {c d : V → V → ℤ}

/-- Move the possible pivot to the end in the second family. -/
def last (p : V) (r : V → ℕ) := Spin.append ({p} : Set V)ᶜ r r

/-- Weighted total of a row and its diagonal pairing with another row. -/
def weighted (p : V) (f : V → ℤ) := ∑ i, direction p i * f i

def diagonal (p : V) (f g : V → ℤ) := ∑ i, direction p i * f i * g i

/-- The missing diagonal is exactly the cost of ties between the
two copies of a common neighbor. -/
lemma mixed_pair {r : V → ℕ} {f g : V → ℤ}
    (side : ∀ i j, f i ≠ 0 → g j ≠ 0 → i ≠ j → sign (r i) (r j) = direction p j) :
    pair r f g = mass f * weighted p g - diagonal p f g := by
  have term (i j : V) : f i * g j * sign (r i) (r j) =
      f i * (direction p j * g j) - pulse i j * (direction p i * f i * g i) := by
    by_cases e : i = j
    · subst j
      simp [pulse]
      ring
    by_cases hi : f i = 0
    · simp [hi]
    by_cases hj : g j = 0
    · simp [hj,pulse,Ne.symm e]
    rw [side _ _ hi hj e]
    simp [pulse,Ne.symm e]
    ring
  unfold pair weighted mass diagonal
  simp only [term,Finset.sum_sub_distrib,← Finset.mul_sum]
  simp_rw [← Finset.sum_mul,sum_pulse,one_mul]

/-- Moving the cut changes a local pairing by two products of totals.
The inputs here are individual blocks and need not be balanced. -/
lemma rotated_pair {r s : V → ℕ} {f g : V → ℤ}
    (side : ∀ i j, f i ≠ 0 → g j ≠ 0 →
      sign (s i) (s j) = sign (r i) (r j) + direction p i - direction p j) :
    pair s f g = pair r f g + weighted p f * mass g - mass f * weighted p g := by
  have term (i j : V) : f i * g j * sign (s i) (s j) =
      f i * g j * sign (r i) (r j) + direction p i * f i * g j - f i * (direction p j * g j) := by
    by_cases hi : f i = 0
    · simp [hi]
    by_cases hj : g j = 0
    · simp [hj]
    rw [side _ _ hi hj]
    ring
  unfold pair weighted mass
  simp only [term,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul]

/-- This correction vanishes at x and y and is counted with the
opposite sign at the common neighbors. -/
def correction (x y p : V) (c d : V → V → ℤ) (i : V) :=
  direction p i * (c i x * d i y - c i y * d i x)

lemma correction_zero (p : V) (hc : Circulation G c) (hd : Circulation G d)
    (hi : i ∈ ({x,y} : Set V)) : correction x y p c d i = 0 := by
  rcases hi with rfl | hi
  · simp [correction,hc.support _ _ G.irrefl,hd.support _ _ G.irrefl]
  · rw [show i = y from hi]
    simp [correction,hc.support _ _ G.irrefl,hd.support _ _ G.irrefl]

lemma sum_correction (x y p : V) (hc : Circulation G c) (hd : Circulation G d) :
    ∑ i, correction x y p c d i =
      diagonal p (trim x y (c x)) (trim x y (d y)) -
      diagonal p (trim x y (d x)) (trim x y (c y)) := by
  unfold diagonal
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ ({x,y} : Set V)
  · rw [correction_zero _ hc hd hi]
    simp [trim_in _ hi]
  · simp only [trim_out _ hi, correction]
    rw [hc.anti i x,hc.anti i y,hd.anti i x,hd.anti i y]
    ring

lemma mark_of_trim (hc : Circulation G c) (h : trim x y (c x) i ≠ 0) : i ∈ marks G x y := by
  have hi := keep_ne h
  exact ⟨fun e => hi.1 (.inr e),Spin.adj hc hi.2⟩

lemma mark_of_trim' (hc : Circulation G c) (h : trim x y (c y) i ≠ 0) : i ∈ marks G y x := by
  have hi := keep_ne h
  exact ⟨fun e => hi.1 (.inl e),Spin.adj hc hi.2⟩

namespace Layout
variable (L : Layout G x y)

lemma last_sign (hi : i ∈ marks G y x) (hj : j ∈ marks G y x) :
    sign (last L.pivot (L.D.rank x) i) (last L.pivot (L.D.rank x) j) =
      sign (L.D.rank x i) (L.D.rank x j) + direction L.pivot i - direction L.pivot j := by
  let r := L.D.rank x
  have lt {a b : V} (h : a ≠ L.pivot) (k : b = L.pivot) :
      last L.pivot r a < last L.pivot r b :=
    append_lt _ _ (show a ∈ ({L.pivot} : Set V)ᶜ from h)
      (show b ∉ ({L.pivot} : Set V)ᶜ from fun e => e k)
  by_cases ei : i = L.pivot <;> by_cases ej : j = L.pivot
  · rw [ei,ej]
    simp
  · rw [sign_gt (lt ej ei),sign_lt (L.early i hi j hj ei (fun e => ej (e.symm.trans ei)))]
    simp [direction,ei,ej]
  · rw [sign_lt (lt ei ej),sign_gt (L.early j hj i hi ej (fun e => ei (e.symm.trans ej)))]
    simp [direction,ei,ej]
  · unfold last
    rw [append_in _ _ (show i ∈ ({L.pivot} : Set V)ᶜ from ei)
        (show j ∈ ({L.pivot} : Set V)ᶜ from ej)]
    simp [direction,ei,ej]

/-- The total contribution of the two split vertices after omitting
their common edge, which will be placed first in both local orders. -/
theorem split_pair (ne : x ≠ y) (hc : Circulation G c) (hd : Circulation G d) :
    pair (L.D.rank x) (trim x y (c x)) (trim x y (d x)) +
    pair (last L.pivot (L.D.rank x)) (trim x y (c y)) (trim x y (d y)) =
    pair (L.D.rank x) (flow x y c x) (flow x y d x) + ∑ i, correction x y L.pivot c d i := by
  have mixed {f g : V → V → ℤ} (hf : Circulation G f) (hg : Circulation G g) :
      pair (L.D.rank x) (trim x y (f x)) (trim x y (g y)) =
        mass (trim x y (f x)) * weighted L.pivot (trim x y (g y)) -
          diagonal L.pivot (trim x y (f x)) (trim x y (g y)) :=
    mixed_pair fun i j fi gj => L.compare i (mark_of_trim hf fi) j (mark_of_trim' hg gj)
  have rotate := rotated_pair (r := L.D.rank x) (s := last L.pivot (L.D.rank x))
    (f := trim x y (c y)) (g := trim x y (d y)) (p := L.pivot)
    (fun _ _ ci dj => L.last_sign (mark_of_trim' hc ci) (mark_of_trim' hd dj))
  have cm : mass (trim x y (c x)) = -mass (trim x y (c y)) := by
    have := balanced_sum ne hc
    omega
  have dm : mass (trim x y (d x)) = -mass (trim x y (d y)) := by
    have := balanced_sum ne hd
    omega
  rw [rotate,center,center,pair_add_left,pair_add_right,pair_add_right,
    pair_swap _ (trim x y (c y)) (trim x y (d x)), mixed hc hd, mixed hd hc, cm, dm,
    sum_correction _ _ _ hc hd]
  ring

end Layout

#print axioms mixed_pair
#print axioms rotated_pair
#print axioms correction_zero
#print axioms sum_correction
#print axioms mark_of_trim
#print axioms mark_of_trim'
#print axioms Layout.last_sign
#print axioms Layout.split_pair

end GNRS.Column.Fold
