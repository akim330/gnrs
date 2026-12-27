import Proofs.Combinatorics.GNRSWidthAvoidPadding
import Proofs.Combinatorics.GNRSWidthAvoidField

/-!
# Distances to a recording station

The pendant metric and the graph metric give exactly the same distance
from a true vertex to an enlarged and an ordinary station respectively.
For a single marker we can also use the particular incidence chosen at
the station. This pointwise comparison is needed for the far group.
-/

noncomputable section
open scoped Classical
namespace GNRS.Width.Display
open SimpleGraph Problem Assembly Metric

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {n k : ℕ} {l : V → V → ℝ}
  {T : Decomposition G n} {a : ℝ} {h : V → ℝ} (P : Display T l h k a)
  {B : Set V} {x y : V} {p : P.X}

/-- Distance in the original graph metric. -/
def toBag (B : Set V) (x : V) : ℝ :=
  let _ := P.hl.metric P.gc
  infDist x B

/-- Distance in the display to the whole recorded set. -/
def reach (B : Set V) (p : P.X) : ℝ :=
  let _ := P.metric
  infDist p (P.record B)

omit [Fintype V] in
theorem record_ne (hb : B.Nonempty) : (P.record B).Nonempty := by
  obtain ⟨x,hx⟩ := hb
  exact ⟨_, P.true_mem.mpr hx⟩

theorem pin_le (x : V) (hp : p ∈ P.record B) :
    P.D (.inl x) (P.pin B p) ≤ P.D (.inl x) p := by
  by_cases eq : Sum.inl x = p
  · subst p
    rw [P.fixes (B := B) (show Sum.inl x ∈ P.anchors B from ⟨x, P.true_mem.mp hp, rfl⟩)]
  rw [pin, P.D_true]
  exact P.project (p := .inl x) (Set.mem_singleton x) (P.attach_mem hp).2 eq

theorem reach_true (B : Set V) (x : V) : P.reach B (.inl x) = P.toBag B x := by
  let _ := P.hl.metric P.gc
  let _ := P.metric
  rcases B.eq_empty_or_nonempty with rfl | hb
  · have empty : P.record ∅ = ∅ := Set.eq_empty_of_forall_notMem fun p hp =>
      (P.attach_mem hp).1
    simp only [reach, toBag, empty, infDist_empty]
  unfold reach toBag
  apply le_antisymm
  · apply (le_infDist hb).mpr
    intro y hy
    change _ ≤ distance G l x y
    rw [← P.D_true]
    exact infDist_le_dist_of_mem (P.true_mem.mpr hy)
  apply (le_infDist (P.record_ne hb)).mpr
  intro q hq
  obtain ⟨y,hy,le⟩ := P.to_true hq x
  exact (infDist_le_dist_of_mem hy).trans le

theorem toBag_nonneg (B : Set V) (x : V) : 0 ≤ P.toBag B x := by
  let _ := P.hl.metric P.gc
  exact infDist_nonneg

theorem toBag_le (x : V) (hy : y ∈ B) : P.toBag B x ≤ distance G l x y := by
  let _ := P.hl.metric P.gc
  exact infDist_le_dist_of_mem hy

theorem reach_zero (hp : p ∈ P.record B) : P.reach B p = 0 := by
  let _ := P.metric
  exact infDist_zero_of_mem hp

theorem reach_lip (B : Set V) (p q : P.X) :
    |P.reach B p - P.reach B q| ≤ P.D p q := by
  let _ := P.metric
  rw [← Real.dist_eq]
  exact ((lipschitz_infDist_pt (P.record B)).dist_le_mul p q).trans (by simp; exact le_rfl)

#print axioms record_ne
#print axioms pin_le
#print axioms reach_true
#print axioms toBag_nonneg
#print axioms toBag_le
#print axioms reach_zero
#print axioms reach_lip

end GNRS.Width.Display
