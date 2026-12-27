import Proofs.Combinatorics.GNRSColumnGeometryParallel

/-!
# Undoing a contraction in the flat rotation system

Put the pair of labels x,y first at every vertex. At these vertices
only one of the labels is an actual incidence. Elsewhere preserve the
old order of the remaining neighbors, with x and y in opposite order
to their separated copies at the merged vertex. Thus the corrections
from the duplicated edges cancel in the sum.
-/

noncomputable section
open scoped Classical
namespace GNRS.Column.Fold
open SimpleGraph Spin

variable {V : Type*} [Fintype V] {G : SimpleGraph V}
  {x y i j p : V} {c d : V → V → ℤ}

/-- The two restored labels are ordered according to which end of the
first block the second incidence came from. -/
def headRank (x p i j : V) : ℕ := if (i = p ↔ j = x) then 0 else 1

omit [Fintype V] in
lemma head_sign (ne : x ≠ y) (p i : V) :
    sign (headRank x p i x) (headRank x p i y) = -direction p i := by
  by_cases eq : i = p <;> simp [headRank,sign,direction,eq,ne.symm]

omit [Fintype V] in
lemma head_inj (ne : x ≠ y) (p i : V) : Set.InjOn (headRank x p i) {x,y} := by
  have diff : headRank x p i x ≠ headRank x p i y := by
    by_cases eq : i = p <;> simp [headRank,eq,ne.symm]
  intro a ha b hb e
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha hb
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
  · rfl
  · exact (diff e).elim
  · exact (diff e.symm).elim
  · rfl

/-- Evaluate the internal pairing on two specified incidences. -/
lemma pair_two (r : V → ℕ) (f g : V → ℤ) (ne : x ≠ y) :
    pair r (keep {x,y} f) (keep {x,y} g) =
      sign (r x) (r y) * (f x * g y - f y * g x) := by
  have row (a b : V) : keep {x,y} f a * keep {x,y} g b * sign (r a) (r b) =
      keep {x,y} (fun i => keep {x,y} (fun j => f i * g j * sign (r i) (r j)) b) a := by
    unfold keep
    split_ifs <;> simp
  unfold pair
  simp only [row]
  let F (a b : V) := f a * g b * sign (r a) (r b)
  have rows (a : V) :
      (∑ b, keep {x,y} (fun i => keep {x,y} (F i) b) a) =
        keep {x,y} (fun i => F i x + F i y) a := by
    by_cases h : a ∈ ({x,y} : Set V)
    · simp only [keep_in h,Seam.sum_two _ ne]
    · simp only [keep_out h,Finset.sum_const_zero]
  change (∑ a, ∑ b, keep {x,y} (fun i => keep {x,y} (F i) b) a) = _
  simp only [rows,Seam.sum_two _ ne,F,sign_self]
  rw [sign_swap (r y) (r x)]
  ring

namespace Layout
variable (L : Layout G x y)

/-- Outside the first two labels, use the split order at x,y and
the old local order at every unaffected vertex. -/
def later (i : V) :=
  if i = x then L.D.rank x else if i = y then last L.pivot (L.D.rank x) else L.D.rank i

def rank (i : V) := Spin.append {x,y} (headRank x L.pivot i) (L.later i)

lemma rank_inj (ne : x ≠ y) (i : V) : Set.InjOn (L.rank i) (G.neighborSet i) := by
  refine append_inj ((head_inj ne _ _).mono Set.inter_subset_right) ?_
  unfold later
  split
  · rename_i eq
    subst i
    intro u hu v hv
    exact L.D.inj x (mark_left ne ⟨fun e => hu.2 (.inr e), hu.1⟩)
      (mark_left ne ⟨fun e => hv.2 (.inr e), hv.1⟩)
  split
  · rename_i eq
    subst i
    have inj : Set.InjOn (L.D.rank x) (G.neighborSet y \ {x,y}) := by
      intro u hu v hv
      exact L.D.inj x (mark_right ne ⟨fun e => hu.2 (.inl e),hu.1⟩)
        (mark_right ne ⟨fun e => hv.2 (.inl e),hv.1⟩)
    exact append_inj (inj.mono Set.inter_subset_left) (inj.mono Set.sdiff_subset)
  · rename_i ny
    intro u hu v hv
    exact L.D.inj i (old hu.1 ny (fun e => hu.2 (.inr e)))
      (old hv.1 ny (fun e => hv.2 (.inr e)))

/-- Comparing the restored copies contributes the negative of the
correction left by the split order. -/
lemma local_pair (ne : x ≠ y) (hc : Circulation G c) (hd : Circulation G d) (i : V) :
    pair (L.rank i) (c i) (d i) =
      pair (L.later i) (trim x y (c i)) (trim x y (d i)) - correction x y L.pivot c d i := by
  have head : pair (L.rank i) (keep {x,y} (c i)) (keep {x,y} (d i)) =
      -correction x y L.pivot c d i := by
    rw [pair_two _ _ _ ne]
    have hx : x ∈ ({x,y} : Set V) := by simp
    have hy : y ∈ ({x,y} : Set V) := by simp
    unfold rank
    rw [append_in _ _ hx hy,head_sign ne, neg_mul]
    rfl
  have tail' : pair (L.rank i) (trim x y (c i)) (trim x y (d i)) =
      pair (L.later i) (trim x y (c i)) (trim x y (d i)) :=
    Spin.congr fun _ _ h k => append_out _ _ (keep_ne h).1 (keep_ne k).1
  rw [pair_cut (r := L.rank i) _ _ {x,y} (hc.balance i) (hd.balance i)
    (fun _ ha _ hb _ _ => append_lt _ _ ha hb),head]
  rw [← tail']
  exact neg_add_eq_sub _ _

/-- At a vertex other than x,y the old first block carries only one
possible incidence, namely the one to the survivor. -/
lemma old_local (ne : x ≠ y) (hc : Circulation G c) (hd : Circulation G d)
    (hi : i ∉ ({x,y} : Set V)) :
    pair (L.later i) (trim x y (c i)) (trim x y (d i)) =
      pair (L.D.rank i) (flow x y c i) (flow x y d i) := by
  have hc' := circulation ne hc
  have hd' := circulation ne hd
  have eq {u : V} (hu : u ∈ ({x,y} : Set V)) (e : (folded G x y).Adj i u) : u = x :=
    (Set.mem_insert_iff.mp hu).resolve_right e.2.1
  have active (u : V) (hu : flow x y c i u ≠ 0 ∨ flow x y d i u ≠ 0) :
      (folded G x y).Adj i u := hu.elim (Spin.adj hc') (Spin.adj hd')
  have first (u : V) (hu : u ∈ ({x,y} : Set V)) (v : V) (hv : v ∉ ({x,y} : Set V))
      (au : flow x y c i u ≠ 0 ∨ flow x y d i u ≠ 0)
      (av : flow x y c i v ≠ 0 ∨ flow x y d i v ≠ 0) : L.D.rank i u < L.D.rank i v := by
    obtain rfl := eq hu (active u au)
    exact lt_of_le_of_ne (L.normal i hi v) fun h =>
      hv ((L.D.inj i (active _ au) (active v av) h) ▸ hu)
  have rest (f : V → V → ℤ) : keep ({x,y} : Set V)ᶜ (flow x y f i) = trim x y (f i) := by
    ext j
    by_cases hj : j ∈ ({x,y} : Set V)
    · exact (trim_in _ hj).trans (trim_in _ hj).symm
    · exact (trim_out _ hj).trans ((elsewhere f hi hj).trans (trim_out _ hj).symm)
  rw [pair_cut _ _ {x,y} (hc'.balance i) (hd'.balance i) first,
    pair_atom _ _ _ {x,y} (fun _ hu _ hv a b =>
      (eq hu (Spin.adj hc' a)).trans (eq hv (Spin.adj hd' b)).symm),zero_add,rest,rest]
  have ix : i ≠ x := fun e => hi (.inl e)
  have iy : i ≠ y := fun e => hi (.inr e)
  simp [later,ix,iy]

end Layout

/-- Two summands may change, all others agree. -/
lemma sum_replace (ne : x ≠ y) (f g : V → ℤ)
    (rest : ∀ i, i ∉ ({x,y} : Set V) → f i = g i)
    (k : ℤ) (eq : f x + f y = g x + g y + k) : ∑ i, f i = (∑ i, g i) + k := by
  have h (u : V → ℤ) : mass u = u x + u y + mass (trim x y u) := by
    have h' := congrArg mass (keep_split {x,y} u)
    rw [mass_add,show mass (keep {x,y} u) = u x + u y from Seam.sum_two _ ne] at h'
    exact h'
  have same : trim x y f = trim x y g := by
    ext i
    by_cases hi : i ∈ ({x,y} : Set V)
    · rw [trim_in _ hi,trim_in _ hi]
    · rw [trim_out _ hi,trim_out _ hi,rest _ hi]
  change mass f = mass g + k
  rw [h f,h g,eq,same]
  ring

/-- Undo the contraction and cancel every common-neighbor correction
with its counterpart at the two split vertices. -/
theorem Layout.unfold_rotation (L : Layout G x y) (ne : x ≠ y) : Nonempty (Rotation G) := by
  refine ⟨⟨L.rank,L.rank_inj ne,?_⟩⟩
  intro c d hc hd
  let f (i : V) := pair (L.later i) (trim x y (c i)) (trim x y (d i))
  let g (i : V) := pair (L.D.rank i) (flow x y c i) (flow x y d i)
  have zero : ∑ i, g i = 0 := L.D.flat _ _ (circulation ne hc) (circulation ne hd)
  have gy : g y = 0 := by
    unfold g
    rw [isolated ne]
    simp [pair]
  have endpoints : f x + f y = g x + g y + ∑ i, correction x y L.pivot c d i := by
    rw [gy,add_zero]
    simpa only [f,g,Layout.later,ite_true,ite_eq_right ne.symm] using L.split_pair ne hc hd
  have total := sum_replace ne f g (fun _ => L.old_local ne hc hd) _ endpoints
  rw [zero,zero_add] at total
  simp_rw [L.local_pair ne hc hd,Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr total

#print axioms head_sign
#print axioms head_inj
#print axioms pair_two
#print axioms Layout.rank_inj
#print axioms Layout.local_pair
#print axioms Layout.old_local
#print axioms sum_replace
#print axioms Layout.unfold_rotation

end GNRS.Column.Fold
