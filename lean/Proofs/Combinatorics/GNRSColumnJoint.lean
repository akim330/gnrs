import Proofs.Combinatorics.GNRSColumnChartBatch
import Proofs.Combinatorics.GNRSColumnProduct

/-!
# Joining component proposals into a single numerical edit

The component assigned to a point is selected by the band tiling
before any interpolation noise is exposed. Every other component
keeps the old value there. In a fixed old chart all proposals move
in the same orientation, so the chosen value is an oriented maximum
of the individual fields, including the unchanged field. This gives
the slope estimate even across different components and band ends.
-/

noncomputable section
open scoped Classical
namespace GNRS.Column.Root.Contour
open SimpleGraph

variable {V J : Type*} [Fintype V] {G : SimpleGraph V} {l : V → V → ℝ} {o : V}
  {R : Root G l o} {D : R.Contour} {κ r s : ℝ} {can σ : Bool}
  {F : Plane (R.Index × ℝ)} {A : Valid D κ r can F} {ι : J → Type*}
  {loc : R.Index × ℝ → Option J} {C : ∀ j, Award D (ι j)}

/-- The comparison sign is common throughout one old identifier. -/
def Valid.polarity (A : Valid D κ r can F) (σ : Bool) (x : R.Index × ℝ) :=
  (A.model (F.name x)).direction σ

/-- Local assumptions for simultaneously recording a family of
proposals. The fresh names carry the component index as well as the
local name. -/
structure Joint (A : Valid D κ r can F) (s : ℝ) (σ : Bool)
    (loc : R.Index × ℝ → Option J) (C : ∀ j, Award D (ι j)) : Prop where
  supported : ∀ j x i, (C j).pick x = some i → loc x = some j
  allowed : ∀ j x i, (C j).pick x = some i → ((C j).desc i).Allowed can s x
  inside : ∀ j x i, (C j).pick x = some i → F.common D.links.metric x r
  direction : ∀ j x, withSign (A.polarity σ x) (F.field x) ≤
    withSign (A.polarity σ x) ((C j).signal F κ x)
  edit : ∀ j, Plane.Edit D.links.metric Prod.snd r F ((C j).new A) ((C j).signal F κ)

namespace Joint

variable (loc C) [Fintype J]

/-- Attach a component index to a local branch label. -/
def combined : Award D (Σ j, ι j) where
  pick x :=
    match loc x with
    | none => none
    | some j => ((C j).pick x).map (Sigma.mk j)
  finite := by
    let U := fun j => Option.map (Sigma.mk j) '' Set.range (C j).pick
    have finite : (⋃ j, U j).Finite :=
      Set.finite_iUnion (fun j => (C j).finite.image _)
    apply (finite.insert none).subset
    rintro _ ⟨x,rfl⟩
    dsimp only
    cases h : loc x with
    | none => simp
    | some j =>
      exact Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨j,_,Set.mem_range_self x,rfl⟩)
  desc z := (C z.1).desc z.2

variable {loc C} {x : R.Index × ℝ} {j : J}

lemma pick_at (C : ∀ j, Award D (ι j)) (hj : loc x = some j) :
    (combined loc C).pick x = ((C j).pick x).map (Sigma.mk j) := by
  simp [combined,hj]

lemma pick_out (C : ∀ j, Award D (ι j)) (h : loc x = none) :
    (combined loc C).pick x = none := by simp [combined,h]

lemma signal_at (C : ∀ j, Award D (ι j)) (hj : loc x = some j) :
    (combined loc C).signal F κ x = (C j).signal F κ x := by
  cases e : (C j).pick x <;> simp [Award.signal,combined,hj,e]

lemma signal_out (C : ∀ j, Award D (ι j)) (h : loc x = none) :
    (combined loc C).signal F κ x = F.field x := by simp [Award.signal,pick_out C h]

lemma chosen {i : ι j} (h : (combined loc C).pick x = some ⟨j,i⟩) :
    (C j).pick x = some i := by
  cases e : loc x with
  | none => rw [pick_out C e] at h; contradiction
  | some k =>
    rw [pick_at C e] at h
    obtain ⟨v,hv,eq⟩ := Option.map_eq_some_iff.mp h
    cases eq
    exact hv

/-- Regard the old field as an additional candidate. -/
def candidate (F : Plane (R.Index × ℝ)) (κ : ℝ) (C : ∀ j, Award D (ι j)) :
    Option J → R.Index × ℝ → ℝ
  | none => F.field
  | some j => (C j).signal F κ

lemma selected (F : Plane (R.Index × ℝ)) (κ : ℝ) (C : ∀ j, Award D (ι j))
    (loc : R.Index × ℝ → Option J) (x) :
    (combined loc C).signal F κ x = candidate F κ C (loc x) x := by
  cases e : loc x with
  | none => exact signal_out C e
  | some j => exact signal_at C e

variable (h : Joint A s σ loc C)

include h in
lemma raise (x) :
    withSign (A.polarity σ x) (F.field x) ≤
      withSign (A.polarity σ x) ((combined loc C).signal F κ x) := by
  rw [selected]
  cases loc x with
  | none => exact le_rfl
  | some j => exact h.direction j x

include h in
lemma dominates (i : Option J) (x) :
    withSign (A.polarity σ x) (candidate F κ C i x) ≤
      withSign (A.polarity σ x) ((combined loc C).signal F κ x) := by
  cases i with
  | none => exact h.raise x
  | some j =>
    by_cases atJ : loc x = some j
    · rw [signal_at C atJ]
      exact le_rfl
    have outside : (C j).pick x = none := by
      cases e : (C j).pick x with
      | none => rfl
      | some i => exact (atJ (h.supported j x i e)).elim
    have back : (C j).signal F κ x = F.field x := by simp [Award.signal,outside]
    rw [candidate,back]
    exact h.raise x

include h in
/-- Use the candidate chosen at each endpoint for the corresponding
one-sided difference. The other endpoint need not lie in that component. -/
theorem slope (hk : 0 ≤ κ) (tiny : κ ≤ 1/1000000) (x y : R.Index × ℝ)
    (short : 10 * D.links.metric x y ≤ r)
    (same : F.common D.links.metric x (D.links.metric x y)) :
    |(combined loc C).signal F κ y - (combined loc C).signal F κ x| ≤
      D.links.metric x y / 10000 := by
  have pol : A.polarity σ y = A.polarity σ x := by
    rw [Valid.polarity, Valid.polarity,same y le_rfl]
  let τ := A.polarity σ x
  have isom (a b : ℝ) : |withSign τ a - withSign τ b| = |a-b| := by
    simpa only [zero_add] using withSign_sub τ 0 a b
  have lip (i : Option J) :
      |withSign τ (candidate F κ C i y) - withSign τ (candidate F κ C i x)| ≤
        D.links.metric x y / 10000 := by
    rw [isom]
    cases i with
    | none => exact A.slope hk tiny x y same
    | some j => exact (h.edit j).slope x y short same
  have hi := h.dominates (loc y) x
  have lo := h.dominates (loc x) y
  rw [pol] at lo
  rw [← isom, abs_le]
  constructor
  · rw [selected F κ C loc x]
    exact (abs_le.mp (lip (loc x))).1.trans (sub_le_sub lo le_rfl)
  · rw [selected F κ C loc y]
    exact (sub_le_sub le_rfl hi).trans (abs_le.mp (lip (loc y))).2

include h in
/-- Every winning descriptor was already valid on its component. -/
def valid (le : s ≤ r) : Valid D κ s can ((combined loc C).new A) :=
  (combined loc C).valid A le fun x z win => h.allowed z.1 x z.2 (chosen win)

include h in
/-- The simultaneous edit, including unchanged behavior at an
old chart boundary and the exact numerical recording alternatives. -/
theorem legal (hr : 0 < r) (hk : 0 ≤ κ) (tiny : κ ≤ 1/1000000) :
    Plane.Edit D.links.metric Prod.snd r F ((combined loc C).new A)
      ((combined loc C).signal F κ) := by
  refine ⟨hr,?_,h.slope hk tiny,(combined loc C).writes A,?_⟩
  · intro v
    cases e : loc v with
    | none => rw [signal_out C e,sub_self,abs_zero]; positivity
    | some j => rw [signal_at C e]; exact (h.edit j).move v
  · intro v w hw diff
    have off : (combined loc C).pick v = none := by
      cases e : (combined loc C).pick v with
      | none => rfl
      | some z => exact (diff (h.inside z.1 v z.2 (chosen e) w hw)).elim
    simp only [Award.new,Award.name,Award.chart,Award.signal,off,A.field,A.transv]
    exact ⟨trivial,trivial,trivial,.inl trivial⟩

/-- When the location is constant on the ball, only the winning
labels within that one component enter the comparison. -/
lemma common_at (A : Valid D κ r can F) (C : ∀ j, Award D (ι j)) {t : ℝ}
    (old : F.common D.links.metric x t) (center : loc x = some j)
    (place : ∀ y, D.links.metric x y ≤ t → loc y = loc x)
    (stable : ((C j).new A).common D.links.metric x t) :
    ((combined loc C).new A).common D.links.metric x t := by
  intro y hy
  apply (combined loc C).name_eq A (old _ hy)
  rw [pick_at C ((place y hy).trans center), pick_at C center]
  exact congrArg _ (congrArg Prod.snd ((C j).key_eq A (stable y hy)))

lemma common_out (A : Valid D κ r can F) (C : ∀ j, Award D (ι j)) {t : ℝ}
    (old : F.common D.links.metric x t) (center : loc x = none)
    (place : ∀ y, D.links.metric x y ≤ t → loc y = loc x) :
    ((combined loc C).new A).common D.links.metric x t := by
  intro y hy
  apply (combined loc C).name_eq A (old _ hy)
  rw [pick_out C ((place y hy).trans center),pick_out C center]

#print axioms combined
#print axioms pick_at
#print axioms pick_out
#print axioms signal_at
#print axioms signal_out
#print axioms chosen
#print axioms selected
#print axioms raise
#print axioms dominates
#print axioms slope
#print axioms valid
#print axioms legal
#print axioms common_at
#print axioms common_out

end Joint
end GNRS.Column.Root.Contour
