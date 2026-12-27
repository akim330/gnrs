import Proofs.Combinatorics.GNRSColumnGeometryLoop
import Proofs.Combinatorics.GNRSColumnGeometryContour

/-!
# Flat rotations supply the full rooted contour

Cut the local order at every parent. A pair of paths from the root
to two tips has a nonzero local intersection term only at the first
fork. There the comparison is exactly the comparison in leaf order.
Consequently two fundamental cycles with alternating ends would
have intersection sum two, contradicting flatness.
-/

noncomputable section
open scoped Classical
namespace GNRS.Column.Root
open SimpleGraph Spin

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {l : V → V → ℝ} {o : V}
  (R : Root G l o) (D : Rotation G) {x : V} {a b : R.Index}

/-- The parent incidence precedes every exit along a path toward a tip. -/
private lemma port_later (first : ∀ x y, D.rank x (R.parent x) ≤ D.rank x y) (nx : x ≠ o)
    (ha : a ≠ R.mate a) (xa : R.Ancestor x (R.base a)) :
    D.rank x (R.parent x) < D.rank x (R.port x a) := by
  obtain ⟨e,ne⟩ := R.port_edge xa ha
  exact lt_of_le_of_ne (first _ _) (fun eq => ne (D.inj x (R.step _ nx).1 e eq))

/-- Both paths have the same entry except at the root, which has none.
The entry terms cancel in the signed comparison. -/
lemma turn_pair (first : ∀ x y, D.rank x (R.parent x) ≤ D.rank x y)
    (ha : a ≠ R.mate a) (hb : b ≠ R.mate b)
    (xa : R.Ancestor x (R.base a)) (xb : R.Ancestor x (R.base b)) :
    pair (D.rank x) (R.turn a x) (R.turn b x) =
      sign (D.rank x (R.port x a)) (D.rank x (R.port x b)) := by
  unfold turn
  by_cases nx : x = o
  · subst x
    simp only [outgoing,incoming,xa,xb,ne_eq,not_true_eq_false,false_and,
      ite_false,ite_true,sub_zero,pair_pulse]
  have la := R.port_later D first nx ha xa
  have lb := R.port_later D first nx hb xb
  simp only [outgoing,incoming,xa,xb,ne_eq,nx,not_false_eq_true,and_self,ite_true]
  rw [Spin.sub_left, Spin.sub_right, Spin.sub_right]
  simp only [pair_pulse, sign_lt lb, sign_gt la, sign_self]
  ring

lemma turn_pair_zero (first : ∀ x y, D.rank x (R.parent x) ≤ D.rank x y)
    (ha : a ≠ R.mate a) (hb : b ≠ R.mate b) (off : ¬R.Fork a b x) :
    pair (D.rank x) (R.turn a x) (R.turn b x) = 0 := by
  by_cases xa : R.Ancestor x (R.base a)
  · by_cases xb : R.Ancestor x (R.base b)
    · have eq : R.port x a = R.port x b := by
        by_contra h
        exact off ⟨xa,xb,h⟩
      rw [R.turn_pair D first ha hb xa xb,eq,sign_self]
    · simp [pair,turn,incoming,outgoing,xb]
  · simp [pair,turn,incoming,outgoing,xa]

/-- Sum over all common vertices. Only the fork can contribute. -/
lemma turn_total (first : ∀ x y, D.rank x (R.parent x) ≤ D.rank x y)
    (ha : a ≠ R.mate a) (hb : b ≠ R.mate b) :
    ∑ x, pair (D.rank x) (R.turn a x) (R.turn b x) =
      sign (R.leafRank D a) (R.leafRank D b) := by
  by_cases e : a = b
  · subst b
    rw [sign_self]
    exact Finset.sum_eq_zero fun x _ => R.turn_pair_zero D first ha ha (fun h => h.2.2 rfl)
  obtain ⟨x,fork⟩ := R.fork_exists e
  rw [Finset.sum_eq_single_of_mem x (Finset.mem_univ _) ?_,
    R.turn_pair D first ha hb fork.1 fork.2.1, R.leaf_sign D ha hb fork]
  exact fun y _ ne => R.turn_pair_zero D first ha hb (fun hy => ne (R.fork_unique hy fork))

/-- The constraint on the four endpoints holds for each pair of
nontrivial terminal pairs, without an assumption of disjointness. -/
lemma tip_identity (first : ∀ x y, D.rank x (R.parent x) ≤ D.rank x y)
    (ha : a ≠ R.mate a) (hb : b ≠ R.mate b) :
    sign (R.leafRank D a) (R.leafRank D b) -
      sign (R.leafRank D a) (R.leafRank D (R.mate b)) -
      (sign (R.leafRank D (R.mate a)) (R.leafRank D b) -
        sign (R.leafRank D (R.mate a)) (R.leafRank D (R.mate b))) = 0 := by
  have eq := D.flat _ _ (R.cycle_flow ha) (R.cycle_flow hb)
  unfold cycleFlow at eq
  simp only [Spin.sub_left, Spin.sub_right, Finset.sum_sub_distrib] at eq
  rw [R.turn_total D first ha hb, R.turn_total D first ha (R.mate_ne hb),
    R.turn_total D first (R.mate_ne ha) hb,
    R.turn_total D first (R.mate_ne ha) (R.mate_ne hb)] at eq
  omega

/-- Any flat rotation system gives the required linear contour for
the chosen predecessor tree, without a bound on its number of arms. -/
theorem contour_of_rotation : Nonempty (Rotation G) → Nonempty R.Contour := by
  rintro ⟨F⟩
  let E := F.shift (fun x => F.rank x (R.parent x))
  have first (x y : V) : E.rank x (R.parent x) ≤ E.rank x y := F.first R.parent x y
  refine ⟨⟨R.leafRank E, R.leaf_inj E, fun _ _ _ _ => R.leaf_block E, ?_⟩⟩
  intro a b left right off
  have ha : a ≠ R.mate a := ne_of_apply_ne _ (left.trans right).ne
  have hb : b ≠ R.mate b := by
    intro eq
    rw [← eq] at off
    omega
  have zero := R.tip_identity E first ha hb
  rw [sign_lt left,sign_gt right] at zero
  rcases off with lo | hi
  · rw [sign_gt lo, sign_gt (lo.trans (left.trans right))] at zero
    omega
  · rw [sign_lt ((left.trans right).trans hi), sign_lt hi] at zero
    omega

#print axioms port_later
#print axioms turn_pair
#print axioms turn_pair_zero
#print axioms turn_total
#print axioms tip_identity
#print axioms contour_of_rotation

end GNRS.Column.Root
