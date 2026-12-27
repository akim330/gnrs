import Proofs.Combinatorics.GNRSColumnChartTransport
import Mathlib.MeasureTheory.Measure.Real

/-!
# Signed masses of vertical increments through repeated updates

This implements the signed integral argument of Appendix A using only
finite measures of differences of sets. The two individual active sets
typically have infinite measure. All computations below take place on
their symmetric difference or another set of finite measure.

A point's history records each field update in the preceding chart.
Rebases disappear from this list by `Chart.record_test`. The original
and final comparisons are allowed to use completely different charts.
-/

noncomputable section
namespace GNRS.Column
open MeasureTheory Set
open scoped symmDiff

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {A B D : Set Ω} {u v : ℝ}

/-- A finite signed increment from A to B, allowing infinite mass
common to both activity sets. -/
structure Increment (μ : Measure Ω) (A B : Set Ω) (u : ℝ) : Prop where
  /-- Original activity is measurable. -/
  left : MeasurableSet A
  /-- Final activity is measurable. -/
  right : MeasurableSet B
  /-- Only a finite mass changes activity. -/
  finite : μ (A ∆ B) ≠ ⊤
  /-- The net gain in activity. -/
  net : μ.real (B \ A) - μ.real (A \ B) = u

namespace Increment

/-- On any finite-measure event containing all changes we can evaluate
the signed increment by ordinary subtraction. -/
lemma localize {E : Set Ω} (ma : MeasurableSet A) (mb : MeasurableSet B)
    (hm : MeasurableSet E) (hf : μ E ≠ ⊤) (he : A ∆ B ⊆ E) :
    μ.real (B \ A) - μ.real (A \ B) = μ.real (B ∩ E) - μ.real (A ∩ E) := by
  have ba : (B ∩ E) \ (A ∩ E) = B \ A := by
    ext ω
    refine ⟨fun h => ⟨h.1.1, fun ha => h.2 ⟨ha, h.1.2⟩⟩, ?_⟩
    exact fun h => ⟨⟨h.1, he (Or.inr h)⟩, fun ha => h.2 ha.1⟩
  have ab : (A ∩ E) \ (B ∩ E) = A \ B := by
    ext ω
    refine ⟨fun h => ⟨h.1.1, fun hb => h.2 ⟨hb, h.1.2⟩⟩, ?_⟩
    exact fun h => ⟨⟨h.1, he (Or.inl h)⟩, fun hb => h.2 hb.1⟩
  have h₁ := measureReal_sdiff_add_inter (s := B ∩ E) (ma.inter hm)
    (measure_ne_top_of_subset inter_subset_right hf)
  have h₂ := measureReal_sdiff_add_inter (s := A ∩ E) (mb.inter hm)
    (measure_ne_top_of_subset inter_subset_right hf)
  rw [ab, inter_comm (A ∩ E) (B ∩ E)] at h₂
  rw [ba] at h₁
  linarith

/-- Both changes live inside one finite set. The intermediate mass
then cancels, even when the intermediate chart is new. -/
lemma trans (h : Increment μ A B u) (k : Increment μ B D v) :
    Increment μ A D (u + v) := by
  let E := (A ∆ B) ∪ (B ∆ D)
  have hm : MeasurableSet E :=
    (h.left.symmDiff h.right).union (k.left.symmDiff k.right)
  have hf : μ E ≠ ⊤ := measure_union_ne_top h.finite k.finite
  have he : A ∆ D ⊆ E := symmDiff_triangle _ _ _
  refine ⟨h.left, k.right, measure_ne_top_of_subset he hf, ?_⟩
  rw [← h.net, ← k.net, localize h.left k.right hm hf he,
    localize h.left h.right hm hf subset_union_left,
    localize k.left k.right hm hf subset_union_right]
  ring

lemma reverse (h : Increment μ A B u) : Increment μ B A (-u) := by
  refine ⟨h.right, h.left, ?_, ?_⟩
  · rw [symmDiff_comm]
    exact h.finite
  · rw [← h.net, neg_sub]

/-- If activity is nested then the whole gain is the signed gain. -/
lemma nested (h : Increment μ A B u) (incl : A ⊆ B) :
    μ (B \ A) = ENNReal.ofReal u := by
  have he := h.net
  rw [sdiff_eq_empty.mpr incl, measureReal_empty, sub_zero] at he
  rw [← he, measureReal_def, ENNReal.ofReal_toReal]
  exact measure_ne_top_of_subset (show B \ A ⊆ A ∆ B from subset_union_right) h.finite

end Increment

namespace Chart

/-- Threshold activity in the common chart for sign-dependent thresholds. -/
def below (C : Chart μ) (t : Bool → ℝ) := {ω | C.Z ω < t (C.sign ω)}

lemma measurable_below (C : Chart μ) (t : Bool → ℝ) : MeasurableSet (C.below t) := by
  have eq : C.below t = ⋃ n : ℕ,
      {ω | t (C.sign ω) - n ≤ C.Z ω ∧ C.Z ω < t (C.sign ω)} := by
    ext ω
    rw [mem_iUnion]
    constructor
    · intro h
      obtain ⟨n, hn⟩ := exists_nat_gt (t (C.sign ω) - C.Z ω)
      exact ⟨n, by linarith, h⟩
    · rintro ⟨n, _, h⟩
      exact h
  rw [eq]
  refine MeasurableSet.iUnion fun n => ?_
  exact (C.interval (fun s => t s - n) t (fun _ => sub_le_self _ (Nat.cast_nonneg _))).1

/-- The labels gained in either sign form a bounded half-open interval.
When that threshold decreases the interval is empty. -/
lemma gained (C : Chart μ) (a b : Bool → ℝ) :
    μ (C.below b \ C.below a) ≠ ⊤ ∧
    μ.real (C.below b \ C.below a) =
      (b false - min (a false) (b false) + (b true - min (a true) (b true))) / 2 := by
  let l := fun s => min (a s) (b s)
  have eq : C.below b \ C.below a =
      {ω | l (C.sign ω) ≤ C.Z ω ∧ C.Z ω < b (C.sign ω)} := by
    ext ω
    simp only [below, mem_sdiff, mem_ofPred_eq, not_lt, l, min_le_iff]
    exact ⟨fun h => ⟨Or.inl h.2, h.1⟩, fun h => ⟨h.2, h.1.resolve_right (not_le.mpr h.2)⟩⟩
  rw [eq, measureReal_def, (C.interval l b (fun _ => min_le_right _ _)).2,
    ENNReal.toReal_ofReal (by
      exact div_nonneg (add_nonneg (sub_nonneg.mpr (min_le_right _ _))
        (sub_nonneg.mpr (min_le_right _ _))) (by norm_num))]
  exact ⟨ENNReal.ofReal_ne_top, rfl⟩

/-- Signed mass depends only on the *mean* threshold in each chart.
No individual half-line is assigned a real mass. -/
theorem signed (C : Chart μ) (a b : Bool → ℝ) :
    Increment μ (C.below a) (C.below b) ((b false + b true - (a false + a true)) / 2) := by
  obtain ⟨fab, hab⟩ := C.gained a b
  obtain ⟨fba, hba⟩ := C.gained b a
  refine ⟨C.measurable_below a, C.measurable_below b, measure_union_ne_top fba fab, ?_⟩
  rw [hab, hba, min_comm (b false), min_comm (b true)]
  ring

/-- A scaled field P shifts the two thresholds oppositely. -/
def region (C : Chart μ) (h P : ℝ) := C.below fun s => h + withSign s P

/-- Signed increments between two field values in a common chart are
exactly the height increments. Thus a field update at a fixed point has
zero net change. -/
theorem increment (C : Chart μ) (h P k Q : ℝ) :
    Increment μ (C.region h P) (C.region k Q) (k - h) := by
  have he := C.signed (fun s => h + withSign s P) (fun s => k + withSign s Q)
  convert he using 1 <;> try rfl
  simp [withSign]
  ring

/-- In a single chart the disagreement interval can be read directly,
including when one of its two versions has zero length. -/
lemma disagreement (C : Chart μ) (a b : Bool → ℝ) :
    μ (C.below a ∆ C.below b) =
      ENNReal.ofReal ((|a false - b false| + |a true - b true|) / 2) := by
  let l := fun s => min (a s) (b s)
  let u := fun s => max (a s) (b s)
  have eq : C.below a ∆ C.below b =
      {ω | l (C.sign ω) ≤ C.Z ω ∧ C.Z ω < u (C.sign ω)} := by
    ext ω
    simp only [mem_symmDiff, below, mem_ofPred_eq, not_lt, l, u, min_le_iff, lt_max_iff]
    constructor
    · rintro (⟨ha, hb⟩ | ⟨hb, ha⟩)
      · exact ⟨Or.inr hb, Or.inl ha⟩
      · exact ⟨Or.inl ha, Or.inr hb⟩
    · rintro ⟨ha | hb, h⟩
      · exact Or.inr ⟨h.resolve_left (not_lt.mpr ha), ha⟩
      · exact Or.inl ⟨h.resolve_right (not_lt.mpr hb), hb⟩
  have width (s : Bool) : u s - l s = |a s - b s| := by
    dsimp [u, l]
    rcases le_total (a s) (b s) with h | h
    · rw [max_eq_right h, min_eq_left h, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr h)]
    · rw [max_eq_left h, min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
  rw [eq, (C.interval l u (fun _ => (min_le_left _ _).trans (le_max_left _ _))).2,
    width, width]

/-- The common-chart formula of `sets.tex`. In particular, at a single
point the mass moved by an update is exactly the field displacement in
threshold units. -/
theorem distance (C : Chart μ) (h P k Q : ℝ) :
    μ (C.region h P ∆ C.region k Q) = ENNReal.ofReal (max |h - k| |P - Q|) := by
  rw [region, region, C.disagreement]
  apply congrArg ENNReal.ofReal
  simp only [withSign, Bool.false_eq_true, ↓reduceIte, abs_eq_max_neg, max_def]
  split_ifs <;> linarith

end Chart

/-- A finite list of comparisons made at a fixed point of height h.
Every field update takes place in one chart. The next update can start
in a different chart provided the underlying activity set agrees. -/
inductive History (μ : Measure Ω) (h : ℝ) (A : Set Ω) : Set Ω → Prop
  | start (meas : MeasurableSet A) : History μ h A A
  | update (C : Chart μ) (P Q : ℝ) (prev : History μ h A (C.region h P)) :
      History μ h A (C.region h Q)

namespace History

/-- Adding one global unused sign preserves all earlier comparisons.
This can be applied to the entire execution, including charts that did
not take part in the rebase. -/
theorem extend (hist : History μ u A B) :
    History (μ.prod Chart.fair) u (Prod.fst ⁻¹' A) (Prod.fst ⁻¹' B) := by
  induction hist with
  | start m => exact .start (m.preimage measurable_fst)
  | update C P Q _ ih => exact .update C.extend P Q ih

/-- Recording an actual winning height branch preserves the history.
The new field is zero, and a new independent sign has been installed. -/
theorem record (C : Chart μ) (F : HeightBranch)
    (hist : History μ u A (C.region u (F.shift u))) :
    History (μ.prod Chart.fair) u (Prod.fst ⁻¹' A) ((C.record F).region u 0) := by
  have eq : (C.record F).region u 0 =
      (Prod.fst : Ω × Bool → Ω) ⁻¹' (C.region u (F.shift u)) := by
    ext p
    have zero (s : Bool) : withSign s 0 = 0 := by simp [withSign]
    simp only [Chart.region, Chart.below, mem_ofPred_eq, mem_preimage, zero, add_zero]
    exact C.record_test F p u
  rw [eq]
  exact hist.extend

/-- Every sequence of such updates has finite total change and exact
signed change zero. -/
theorem balanced (hist : History μ u A B) : Increment μ A B 0 := by
  induction hist with
  | start m => exact ⟨m, m, by simp, by simp⟩
  | update C P Q _ ih => simpa using ih.trans (C.increment u P u Q)

/-- Along an ascending interval final nesting forces the changing label
mass to be its full vertical length, even across distinct final charts.
The initial field is zero in the original global chart. -/
theorem vertical (C : Chart μ)
    (hx : History μ u (C.region u 0) A) (hy : History μ v (C.region v 0) B)
    (asc : A ⊆ B) : μ (B \ A) = ENNReal.ofReal (v - u) := by
  have inc := (hx.balanced.reverse.trans (C.increment u 0 v 0)).trans hy.balanced
  simpa using inc.nested asc

end History

#print axioms Increment.localize
#print axioms Increment.trans
#print axioms Increment.reverse
#print axioms Increment.nested
#print axioms Chart.measurable_below
#print axioms Chart.gained
#print axioms Chart.signed
#print axioms Chart.increment
#print axioms Chart.disagreement
#print axioms Chart.distance
#print axioms History.extend
#print axioms History.record
#print axioms History.balanced
#print axioms History.vertical

end GNRS.Column
