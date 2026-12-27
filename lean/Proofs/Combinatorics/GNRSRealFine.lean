import Proofs.Combinatorics.GNRSRealCompact
import Proofs.Combinatorics.GNRSRealSubdivision
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Refinement with short edges and controlled density

At the midpoint of an edge of a subdivision, every mesh point is at
least half the edge length away. Thus adding a fine metric net makes
all edges short, even after arbitrary further finite refinements.
Mathlib's compact-space uniform continuity theorem applied to the
logarithms of finitely many positive continuous functions then gives
one subdivision controlling the variation of all densities, as needed
in §9 of `Research/GNRSChangingLengths.md`.
-/

noncomputable section
namespace GNRS.Trace.Tight
open SimpleGraph

variable {V : Type*} {G : SimpleGraph V} (T : Tight G) [Fintype V]

/-- The midpoint of a gap cannot use another chart to take a shortcut
to any mark. On the same edge the source lies outside the open gap;
on every other edge a route must enter through an old endpoint. -/
lemma midpoint_far {S : Finset T.Point} {x y : S} (a : T.Gap S x y) (z : S) :
    dist x.val y.val / 2 ≤
      dist z.val (T.edge a.e a.up ((a.lo + a.hi) / 2)) := by
  have hm : (a.lo + a.hi) / 2 ∈ Set.Icc 0 (T.len a.v a.w) := by
    constructor <;> linarith only [a.left, a.strict, a.right]
  rw [a.length_eq, show dist z.val _ = _ from T.distance_edge z.val a.e a.up hm]
  unfold onEdge
  cases h : T.coordinate z.val a.v a.w with
  | none =>
    apply le_min
    · linarith only [a.left, (T.toVertex_route z.val a.v).nonneg]
    · linarith only [a.right, (T.toVertex_route z.val a.w).nonneg]
  | some s =>
    obtain ⟨hs, he⟩ := T.coordinate_some a.e a.up h
    have hnot : ¬ (a.lo < s ∧ s < a.hi) := by
      intro h'
      apply a.free s h'
      rw [T.edge_inside a.e a.up hs, ← he]
      exact z.property
    rcases le_total s a.lo with h' | h'
    · exact le_trans (by linarith only [h']) (neg_le_abs _)
    · rcases h'.eq_or_lt with rfl | h''
      · exact le_trans (by linarith) (neg_le_abs _)
      · have hhi := le_of_not_gt (fun hlt => hnot ⟨h'', hlt⟩)
        exact le_trans (by linarith only [hhi]) (le_abs_self _)

/-- Adjoining a finite net forces every edge to have short length.
Further refinement retains the net and hence the bound. -/
theorem refine_short (W : Finset T.Point) {δ : ℝ} (hδ : 0 < δ) :
    ∃ S : Finset T.Point, W ⊆ S ∧ (∀ v, T.network.pt v ∈ S) ∧
      ∀ M : Finset T.Point, S ⊆ M →
        ∀ x y : M, (T.subdivision M).Adj x y → dist x.val y.val < δ := by
  obtain ⟨S, hW, hv, hn⟩ := T.finite_net W (half_pos hδ)
  refine ⟨S, hW, hv, ?_⟩
  intro M hM x y e
  have gap (u v : M) (a : T.Gap M u v) : dist u.val v.val < δ := by
    obtain ⟨z, hz, hd⟩ := hn (T.edge a.e a.up ((a.lo + a.hi) / 2))
    rw [dist_comm] at hd
    have h := (T.midpoint_far a ⟨z, hM hz⟩).trans_lt hd
    linarith only [h]
  rcases e with h | h <;> obtain ⟨a⟩ := h
  · exact gap x y a
  · rw [dist_comm]
    exact gap y x a

/-- Uniform continuity of log densities on the compact geometric graph.
The minimum is taken over only the required densities, plus a dummy
positive radius to allow an empty index type. -/
lemma density_radius {ι : Type*} [Finite ι] (f : ι → C(T.Point, ℝ))
    (hf : ∀ i x, 0 < f i x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i (x y : T.Point), dist x y < δ → f i x ≤ 2 * f i y := by
  classical
  let _ := Fintype.ofFinite ι
  have each (i : ι) : ∃ r : ℝ, 0 < r ∧ ∀ x y : T.Point, dist x y < r →
      f i x ≤ 2 * f i y := by
    have hc := (f i).continuous.log (fun x => (hf i x).ne')
    obtain ⟨r, hr, h⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous hc) (Real.log 2) (Real.log_pos (by norm_num))
    refine ⟨r, hr, ?_⟩
    intro x y hxy
    have hd := h hxy
    rw [Real.dist_eq] at hd
    apply (Real.log_le_log_iff (hf i x) (mul_pos (by norm_num) (hf i y))).mp
    rw [Real.log_mul (by norm_num) (hf i y).ne']
    exact sub_le_iff_le_add.mp ((le_abs_self _).trans hd.le)
  choose r hr h using each
  let R := insert 1 (Finset.univ.image r)
  let δ := R.min' (Finset.insert_nonempty _ _)
  have hd : 0 < δ := by
    have hδ : δ ∈ R := R.min'_mem _
    rcases Finset.mem_insert.mp hδ with he | hi
    · rw [he]
      norm_num
    · obtain ⟨i, _, he⟩ := Finset.mem_image.mp hi
      rw [← he]
      exact hr i
  refine ⟨δ, hd, ?_⟩
  intro i x y hxy
  exact h i x y (hxy.trans_le (R.min'_le _ (Finset.mem_insert_of_mem
    (Finset.mem_image_of_mem r (Finset.mem_univ i)))))

/-- One finite refinement controls the variation of all given positive
densities throughout each new edge, in either orientation. -/
theorem refine_densities {ι : Type*} [Finite ι] (W : Finset T.Point)
    (f : ι → C(T.Point, ℝ)) (hf : ∀ i x, 0 < f i x) :
    ∃ S : Finset T.Point, W ⊆ S ∧ (∀ v, T.network.pt v ∈ S) ∧
      ∀ M : Finset T.Point, S ⊆ M →
        ∀ x y : M, (T.subdivision M).Adj x y →
          ∀ i, ∀ t ∈ Set.Icc 0 (dist x.val y.val),
            f i ((T.subnetwork M).path x y t) ≤ 2 * f i x.val := by
  obtain ⟨δ, hδ, h⟩ := T.density_radius f hf
  obtain ⟨S, hW, hv, short⟩ := T.refine_short W hδ
  refine ⟨S, hW, hv, ?_⟩
  intro M hM x y e i t ht
  have hl := ((T.subnetwork M).lip x y e).dist_le_mul t 0
  rw [(T.subnetwork M).start x y e, NNReal.coe_one, one_mul, Real.dist_eq, sub_zero,
    abs_of_nonneg ht.1] at hl
  exact h i _ _ (hl.trans_lt (ht.2.trans_lt (short M hM x y e)))

#print axioms midpoint_far
#print axioms refine_short
#print axioms density_radius
#print axioms refine_densities

end GNRS.Trace.Tight
