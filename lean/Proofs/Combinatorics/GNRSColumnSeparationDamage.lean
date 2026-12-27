import Proofs.Combinatorics.GNRSColumnMass
import Proofs.Combinatorics.GNRSColumnChartMass
import Proofs.Combinatorics.GNRSColumnSeparationPacking

/-!
# Survival of ordinary and component separation certificates

In the pinned `main-packing.tex` and `assembly.tex`, later updates can
change the names of the components on many more labels than the labels
whose activity changes at one endpoint. We track exactly three tests,
at the two endpoints and at the separating tip. For ordinary separation
the tip can be the empty event. All comparisons are on the original
label space, which can have infinite measure.
-/

noncomputable section
namespace GNRS.Column.Separation
open MeasureTheory Set Packing
open scoped symmDiff

variable {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Failure of a cutoff gives a certificate in the unmodified chart.
This also applies to the two updated sets before a rebase. -/
theorem field_mass (C : Chart μ) (h P k Q : ℝ) {b : ℝ}
    (gain : b ≤ |h - k| ∨ b ≤ |P - Q|) :
    μ (C.region h P ∆ C.region k Q) ≠ ⊤ ∧
      b ≤ μ.real (C.region h P ∆ C.region k Q) := by
  rw [measureReal_def, C.distance, ENNReal.toReal_ofReal
    ((abs_nonneg _).trans (le_max_left _ _))]
  exact ⟨ENNReal.ofReal_ne_top, le_max_iff.mpr gain⟩

/-- A low tip supplies one half-open interval in the favorable sign.
We use a subset of the three-way event to avoid assuming finiteness of
any individual activity set. The thresholds may have ties in the other
sign. The lower bound G is κ_A j in the tip test. -/
theorem tip_mass (C : Chart μ) (x y e : Bool → ℝ) (s : Bool) {G : ℝ}
    (hG : 0 ≤ G) (hx : G / 2 ≤ x s - e s) (hy : G / 2 ≤ y s - e s) :
    ∃ S : Set Ω, μ S ≠ ⊤ ∧ G / 4 ≤ μ.real S ∧ S ⊆ (C.below x ∩ C.below y) \ C.below e := by
  obtain ⟨_,h⟩ := C.band s (e s) (e s + G / 2) (by linarith)
  refine ⟨_, (h.trans_ne ENNReal.ofReal_ne_top), ?_, ?_⟩
  · rw [measureReal_def, h, ENNReal.toReal_ofReal (by linarith)]
    linarith
  · rintro ω ⟨sign,lo,hi⟩
    simp only [mem_sdiff, mem_inter_iff, Chart.below, mem_ofPred_eq, sign, not_lt]
    exact ⟨⟨by linarith, by linarith⟩,lo⟩

/-- The unfavorable height gap is at most a quarter of the scaled tip
drop. The two endpoint fields differ by at most a quarter of the drop
before multiplication by κ. The additive chart constant cancels. -/
theorem tip_gap {κ j h h₀ s s₀ ref : ℝ} (a : ℝ) (hk : 0 ≤ κ)
    (height : h₀ - h ≤ κ * j / 4) (cutoff : ref - s ≤ j / 4)
    (drop : j ≤ ref - s₀) :
    κ * j / 2 ≤ (h + (a + κ * s)) - (h₀ + (a + κ * s₀)) := by
  linarith only [height, mul_le_mul_of_nonneg_left cutoff hk,
    mul_le_mul_of_nonneg_left drop hk]

/-- For an active path of switches crossing from the strict interior of
a chord, the exit switch touches a terminal column. If all its switches
are at or below the tip and activity is nested there, the tip is active.
The last hypothesis supplies this implication for individual switches. -/
theorem active_tip {link step : ℕ → ℕ → Prop} {x y a b : ℕ}
    (nc : Noncrossing link) (e : link a b) (inside : a < x ∧ x < b)
    (outside : y < a ∨ b < y) (path : Word step (fun _ => True) x y)
    (links : ∀ u v, step u v → link u v) {active : Prop}
    (terminal : ∀ u v, step u v → (v = a ∨ v = b) → active) : active := by
  obtain ⟨u,v,_,_,sw,h,out⟩ :=
    path.exit (fun i => a < i ∧ i < b) inside (by omega)
  have cut := nc _ _ _ _ e (links u v sw) h.1 h.2
  exact terminal u v sw (by omega)

/-- For refined separation keep labels with both endpoints active and
the tip inactive. For ordinary separation use disagreement directly. -/
def test (refined : Bool) (x y tip : Set Ω) : Set Ω :=
  if refined then (x ∩ y) \ tip else x ∆ y

omit [MeasurableSpace Ω] in
/-- If a certificate is damaged, some one of the three activity bits
changed. In particular no union over *other* columns is required. -/
lemma test_change (refined : Bool) (x y t x' y' t' : Set Ω) :
    test refined x y t ⊆
      test refined x' y' t' ∪ (x ∆ x' ∪ y ∆ y' ∪ t ∆ t') := by
  intro ω h
  cases refined <;>
    simp only [test, Bool.false_eq_true, ↓reduceIte, mem_union, mem_sdiff, mem_inter_iff,
      mem_symmDiff] at h ⊢ <;> tauto

/-- Finiteness and mass of activity changes in one system. These costs
measure only the unrefined activity, before taking components. -/
def Movement (μ : Measure Ω) (n : ℕ) (budget : ℕ → ℝ) (a : ℕ → Set Ω) : Prop :=
  ∀ k < n, μ (a k ∆ a (k + 1)) ≠ ⊤ ∧ μ.real (a k ∆ a (k + 1)) ≤ budget k

/-- Measure the part of the original label event still certifying the pair.
It need not decrease monotonically. -/
def retained (μ : Measure Ω) (S : Set Ω) (refined : Bool) (x y t : ℕ → Set Ω) (k : ℕ) : ℝ :=
  μ.real (S ∩ test refined (x k) (y k) (t k))

/-- The one-step damage estimate works for either type of certificate. -/
lemma damage {S : Set Ω} (hf : μ S ≠ ⊤) (refined : Bool) {x y t : ℕ → Set Ω}
    {n : ℕ} {budget : ℕ → ℝ} (hx : Movement μ n budget x)
    (hy : Movement μ n budget y) (ht : Movement μ n budget t) (k : ℕ) (hk : k < n) :
    retained μ S refined x y t k - retained μ S refined x y t (k + 1) ≤ 3 * budget k := by
  let X := x k ∆ x (k+1)
  let Y := y k ∆ y (k+1)
  let T := t k ∆ t (k+1)
  let E (j : ℕ) := S ∩ test refined (x j) (y j) (t j)
  have cover : E k ⊆ E (k+1) ∪ (X ∪ Y ∪ T) := by
    rintro ω ⟨hs, hw⟩
    rcases test_change refined _ _ _ (x (k+1)) (y (k+1)) (t (k+1)) hw with h | h
    · exact .inl ⟨hs,h⟩
    · exact .inr h
  obtain ⟨fx,bx⟩ := hx k hk
  obtain ⟨fy,by'⟩ := hy k hk
  obtain ⟨ft,bt⟩ := ht k hk
  have bound := (measureReal_mono cover
    (measure_union_ne_top (measure_ne_top_of_subset inter_subset_left hf)
      (measure_union_ne_top (measure_union_ne_top fx fy) ft))).trans (measureReal_union_le _ _)
  change μ.real (E k) - μ.real (E (k+1)) ≤ _
  linarith only [bound, measureReal_union_le (μ := μ) (X ∪ Y) T,
    measureReal_union_le (μ := μ) X Y, bx, by', bt]

variable [Fintype V] (A : System V Ω) (a b : V)

omit [Fintype V] in
/-- A final witness always pays for at least one of the two directed
disagreements. For a refined witness both directions actually pay. -/
lemma final_cover (refined : Bool) (t : Set Ω)
    (barrier : refined = true → ∀ ω, A.rel ω a b → ω ∈ t) :
    test refined {ω | A.active ω a} {ω | A.active ω b} t ⊆ A.loss a {b} ∪ A.loss b {a} := by
  intro ω h
  cases refined with
  | false =>
    change (A.active ω a ∧ ¬ A.active ω b) ∨ A.active ω b ∧ ¬ A.active ω a at h
    rcases h with ⟨ha,hb⟩ | ⟨hb,ha⟩
    · exact .inl ⟨ha,b,rfl,fun r => hb (A.trans (A.symm r) r)⟩
    · exact .inr ⟨hb,a,rfl,fun r => ha (A.trans (A.symm r) r)⟩
  | true =>
    exact .inl ⟨h.1.1,b,rfl,fun r => h.2 (barrier rfl ω r)⟩

/-- A successful execution gives the full certificate trajectory used in
`Trial`. The parameter `r k` is the scale of the kth finer step. Applying
this to either system gives a bound on the sum of the two costs. -/
theorem certificate (refined : Bool) (n : ℕ) (x y t : ℕ → Set Ω)
    (fx : x n = {ω | A.active ω a}) (fy : y n = {ω | A.active ω b})
    (barrier : refined = true → ∀ ω, A.rel ω a b → ω ∈ t n)
    (fab : A.μ (A.loss a {b}) ≠ ⊤) (fba : A.μ (A.loss b {a}) ≠ ⊤)
    (S : Set Ω) (hf : A.μ S ≠ ⊤) (good : S ⊆ test refined (x 0) (y 0) (t 0))
    {G M : ℝ} (gain : G ≤ A.μ.real S) (r : ℕ → ℝ)
    (hx : Movement A.μ n (fun k => M * r k) x)
    (hy : Movement A.μ n (fun k => M * r k) y)
    (ht : Movement A.μ n (fun k => M * r k) t) :
    ∃ cert : ℕ → ℝ, G ≤ cert 0 ∧
      (∀ k < n, cert k - cert (k + 1) ≤ 3 * M * r k) ∧ cert n ≤ A.law.cost a b := by
  refine ⟨retained A.μ S refined x y t, ?_, ?_, ?_⟩
  · rwa [retained, inter_eq_self_of_subset_left good]
  · intro k hk
    rw [mul_assoc]
    exact damage hf refined hx hy ht k hk
  · rw [retained, fx, fy, (A.pair a b fab fba).2]
    exact (measureReal_mono
      (inter_subset_right.trans (final_cover A a b refined (t n) barrier))
      (measure_union_ne_top fab fba)).trans (measureReal_union_le _ _)

#print axioms field_mass
#print axioms tip_mass
#print axioms tip_gap
#print axioms active_tip
#print axioms test_change
#print axioms damage
#print axioms final_cover
#print axioms certificate

end GNRS.Column.Separation
