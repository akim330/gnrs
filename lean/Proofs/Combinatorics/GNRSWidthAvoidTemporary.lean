import Proofs.Combinatorics.GNRSWidthAvoidDistance

/-!
# Temporary common-bag pair

For `sub:widthbag` of `Papers/gnrs-article.tex`, draw a true bag vertex
uniformly and use the distance to its union with the incoming recording
station. This expression applies to the empty incoming station at the
root as well. An empty bag needs no tests and may choose any true vertex.
-/

noncomputable section
open scoped Classical
namespace GNRS.Width
open Metric SimpleGraph Problem Assembly Avoid Finset

/-- A finite draw of a vertex with probability at least `1/k` at every
member of a set of size at most `k`. Reindex by a small finite type. -/
theorem Trial.choose_vertex {V : Type*} [Finite V] [Nonempty V] {k : ℕ}
    (W : Set V) (hw : W.ncard ≤ k) :
    ∃ U : Trial V, ∀ y ∈ W, 1 / (k:ℝ) ≤ U.chance (· = y) := by
  rcases W.eq_empty_or_nonempty with rfl | ne
  · exact ⟨fixed (Classical.arbitrary V), fun _ hy => False.elim hy⟩
  let := Fintype.ofFinite W
  let e := Fintype.equivFin W
  have nonempty := ne.to_subtype
  have pos : 0 < (Fintype.card W:ℝ) := by exact_mod_cast Fintype.card_pos
  let U : Trial V :=
    { Ω := Fin (Fintype.card W)
      finite := inferInstance
      w _ := 1 / (Fintype.card W:ℝ)
      pos _ := by positivity
      total := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ pos.ne']
      val i := (e.symm i).val }
  refine ⟨U, ?_⟩
  intro y hy
  have h : Fintype.card W ≤ k := by
    rw [Set.fintypeCard_eq_ncard]; exact hw
  refine (one_div_le_one_div_of_le pos (Nat.cast_le.mpr h)).trans ?_
  apply U.chance_one _ (i := e ⟨y,hy⟩)
  change (e.symm (e ⟨y,hy⟩)).val = y
  simp

namespace Avoid
variable {X : Type*} [PseudoMetricSpace X]

/-- The auxiliary point is part of the zero set for every grid draw. -/
def temp (B : Set X) (w : X) (u : ℝ) (x : X) := infDist x (insert w B) * u

theorem temp_free (B : Set X) (w : X) {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) :
    Free dist B (temp B w u) := by
  refine ⟨?_, ⟨w, ?_⟩, ?_, ?_⟩
  · intro x hx
    rw [temp, infDist_zero_of_mem (Set.mem_insert_of_mem _ hx), zero_mul]
  · rw [temp, infDist_zero_of_mem (Set.mem_insert _ _), zero_mul]
  · exact fun _ => mul_nonneg infDist_nonneg hu.1
  intro x y
  rw [temp, temp, ← sub_mul, abs_mul, abs_of_nonneg hu.1]
  refine (mul_le_of_le_one_right (abs_nonneg _) hu.2).trans ?_
  rw [← Real.dist_eq]
  apply ((lipschitz_infDist_pt (insert w B)).dist_le_mul x y).trans
  simp only [NNReal.coe_one, one_mul]
  linarith only [dist_nonneg (x := x) (y := y)]

variable [Finite X] {H R h0 : X → ℝ} {A B : Set X} {π : X → X}
  {k m : ℕ} {M b a : ℝ} {x y : X}

/-- Conditional on choosing the second endpoint, the only remaining
random draw has the desired slope at the first. -/
theorem temp_pair (cfg : Parameters k m (a/16) 1 (1/2))
    (S : Station dist H R A B π k m M b) (hM : 0 < M) (ha : 0 < a) (small : a ≤ 1)
    (base : Prepared dist H h0 a) (pos : 0 < dist x y)
    (far : ∀ z ∈ B, dist x y / 16 ≤ dist x z) :
    1/2 ≤ ((grid cfg.n₀).map (temp B y)).chance
      (PairTest h0 a B x y (cfg.δ*dist x y)) := by
  have lo : dist x y / 16 ≤ infDist x (insert y B) := by
    apply (le_infDist (Set.insert_nonempty _ _)).mpr
    rintro z (rfl | hz)
    · linarith only [pos]
    · exact far z hz
  have hi : infDist x (insert y B) ≤ dist x y := infDist_le_dist_of_mem (Set.mem_insert _ _)
  rw [Trial.chance_map]
  conv_lhs => rw [show (1:ℝ)/2 = 1-1/2 by norm_num]
  apply cfg.pair S le_rfl pos hM ha base (temp_free _ _ ⟨le_rfl,zero_le_one⟩)
    (v := infDist x (insert y B))
  · intro u z hz
    simp only [temp,infDist_zero_of_mem (Set.mem_insert_of_mem _ hz),zero_mul]
  · intro u
    simp only [temp,infDist_zero_of_mem (Set.mem_insert _ _),zero_mul]
  · intro u t
    rw [temp,temp,mul_sub]
  · linarith only [mul_le_mul_of_nonneg_left lo ha.le]
  · rw [one_mul]
    exact (mul_le_of_le_one_left infDist_nonneg small).trans hi

end Avoid

namespace Display
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {n k : ℕ} {l : V → V → ℝ}
  {T : Decomposition G n} {a α : ℝ} {h : V → ℝ} (P : Display T l h k a)
  {B : Set V} {i : Fin (n+1)}

/-- One trial for the whole bag and all preparations, including the
root bag where the incoming station is empty. -/
theorem temporary (cfg : Parameters k (perScale k a) (α/16) 1 (1/2)) (ha : 0 < α)
    (small : α ≤ 1) (sub : B ⊆ T.bag i) :
    ∃ Q : Trial (P.X → ℝ), Q.All (Free P.D (P.record B)) ∧
      ∀ h0, Prepared P.D P.H h0 α → ∀ x y, y ∈ T.bag i → 0 < distance G l x y →
        (B.Nonempty → distance G l x y / 16 ≤ P.toBag B x) →
        (1 / (k:ℝ)) * (1/2) ≤ Q.chance
          (PairTest h0 α (P.record B) (.inl x) (.inl y) (cfg.δ*distance G l x y)) := by
  let _ := P.metric
  have ne := P.gc.nonempty
  obtain ⟨U, hit⟩ := Trial.choose_vertex _ (P.width i)
  let draw (w : V) := (grid cfg.n₀).map (temp (P.record B) (.inl w))
  refine ⟨U.bind draw, ?_, ?_⟩
  · apply Trial.bind_all
    intro j t
    exact temp_free _ _ (grid_unit _ t)
  intro h0 base x y hy pos far
  apply U.chance_cond (hit y hy) (by norm_num)
  intro j eq
  change U.val j = y at eq
  rw [eq]
  rw [← P.D_true x y] at pos ⊢
  apply temp_pair cfg (P.station sub) (zero_lt_one.trans_le (cover_pos k)) ha small base pos
  intro z hz
  obtain ⟨q, hq, bound⟩ := P.to_true hz x
  change P.D (.inl x) (.inl y) / 16 ≤ P.D (.inl x) z
  rw [P.D_true]
  exact ((far ⟨q,hq⟩).trans (P.toBag_le x hq)).trans bound

end Display

#print axioms Trial.choose_vertex
#print axioms Avoid.temp_free
#print axioms Avoid.temp_pair
#print axioms Display.temporary

end GNRS.Width
