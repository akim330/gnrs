import Proofs.Combinatorics.GNRSExtendBall
import Proofs.Combinatorics.GNRSExtendMix

/-!
# An ambient law on a union of shortest paths

For `sub:paths` in `Papers/gnrs-article.tex`, a nearest vertex of the
path yields one inequality involving both distance functions. Keeping
their sum gives factor `1/(4s)` for every pair with at least one
endpoint on one of the `s` paths. The stated terminal factor `1/(8s)`
is an immediate consequence. Singleton paths are allowed.
-/

noncomputable section
namespace GNRS.Extend
open Assembly Metric SimpleGraph Problem

variable {V : Type*} [Fintype V] {h : V → ℝ} {Z : Set V} {s : ℕ}

section Metric
variable [MetricSpace V]

omit [Fintype V] in
/-- The distance to a fixed nonempty closed set is a contraction.
Mathlib's bound also covers the empty set. -/
lemma inf_lip (P : Set V) (x y : V) : |infDist x P - infDist y P| ≤ dist x y := by
  simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using
    (lipschitz_infDist_pt P).dist_le_mul x y

/-- A point of the path and the projection of the far endpoint have
exact distance given by the difference of distances from the start.
Moving the projection to the endpoint costs at most twice its distance
to the path. -/
lemma projection (P : Set V) (o : V)
    (iso : ∀ x ∈ P, ∀ y ∈ P, |dist o x - dist o y| = dist x y)
    (x : V) (hx : x ∈ P) (y : V) :
    dist x y ≤ |dist o x - dist o y| + 2 * |infDist x P - infDist y P| := by
  obtain ⟨z, he⟩ := nearest (show P.Nonempty from ⟨x, hx⟩) y
  have ht := dist_triangle x (z : V) y
  rw [← iso x hx _ z.property, dist_comm (z : V) y, ← he] at ht
  have hu := abs_dist_sub_le y (z : V) o
  rw [dist_comm y o, dist_comm (z : V) o, ← he] at hu
  rw [infDist_zero_of_mem hx, zero_sub, abs_neg, abs_of_nonneg infDist_nonneg]
  linarith only [ht, hu, abs_sub_le (dist o x) (dist o y) (dist o z)]

/-- Average the paired sweeps using distance to the path and distance
to its initial vertex. -/
theorem one_path (hh : ∀ x y, |h x - h y| ≤ dist x y)
    (P : Set V) (o : V) (iso : ∀ x ∈ P, ∀ y ∈ P, |dist o x - dist o y| = dist x y) :
    ∃ L : Law V, (∀ x y, L.oneMass x - L.oneMass y = h x - h y) ∧
      (∀ x y, L.cost x y ≤ dist x y) ∧ ∀ x ∈ P, ∀ y, dist x y / 4 ≤ L.cost x y := by
  obtain ⟨M, hm, hm'⟩ := Law.paired h (dist o)
  obtain ⟨N, hn, hn'⟩ := Law.paired h (fun x => infDist x P)
  obtain ⟨L, hl, hd⟩ := halfway M N hm hn
  refine ⟨L, hl, ?_, ?_⟩
  · intro x y
    rw [hd, hm', hn']
    have hu := abs_dist_sub_le x y o
    rw [dist_comm x o, dist_comm y o] at hu
    linarith only [max_le (hh x y) hu, max_le (hh x y) (inf_lip P x y)]
  · intro x hx y
    rw [hd, hm', hn']
    have hm₁ := le_max_right |h x - h y| |dist o x - dist o y|
    have hn₁ := le_max_right |h x - h y| |infDist x P - infDist y P|
    linarith only [projection P o iso x hx y, hm₁, hn₁, abs_nonneg (dist o x - dist o y)]

/-- One path index in the uniform mixture supplies the lower bound.
No disjointness of the paths is needed. -/
theorem paths_strong (hs : 0 < s) (hh : ∀ x y, |h x - h y| ≤ dist x y)
    (P : Fin s → Set V) (o : Fin s → V)
    (iso : ∀ i, ∀ x ∈ P i, ∀ y ∈ P i, |dist (o i) x - dist (o i) y| = dist x y)
    (cover : Z ⊆ ⋃ i, P i) :
    ∃ M : Law V, (∀ x y, M.oneMass x - M.oneMass y = h x - h y) ∧
      (∀ x y, M.cost x y ≤ dist x y) ∧
      ∀ x ∈ Z, ∀ y, 1 / (4 * (s : ℝ)) * dist x y ≤ M.cost x y := by
  choose L hm hu hd using fun i => one_path hh (P i) (o i) (iso i)
  obtain ⟨M, hm', hu', hl'⟩ := uniform hs L hm hu
  refine ⟨M, hm', hu', fun x hx y => ?_⟩
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (cover hx)
  have hp : (0 : ℝ) < s := by exact_mod_cast hs
  apply le_trans _ (hl' i x y)
  rw [show 1 / (4 * (s : ℝ)) * dist x y = (s : ℝ)⁻¹ * (dist x y / 4) by ring]
  exact mul_le_mul_of_nonneg_left (hd i x hi y) (inv_pos.mpr hp).le

/-- The ambient terminal law with the factor in `sub:paths`. -/
theorem paths (hs : 0 < s) (hh : ∀ x y, |h x - h y| ≤ dist x y)
    (P : Fin s → Set V) (o : Fin s → V)
    (iso : ∀ i, ∀ x ∈ P i, ∀ y ∈ P i, |dist (o i) x - dist (o i) y| = dist x y)
    (cover : Z ⊆ ⋃ i, P i) :
    Ambient dist Z h (1 / (8 * (s : ℝ))) := by
  obtain ⟨M, hm, hu, hl⟩ := paths_strong hs hh P o iso cover
  have hp : (0 : ℝ) < s := by exact_mod_cast hs
  refine ⟨M, hm, hu, fun x hx y _ => le_trans ?_ (hl x hx y)⟩
  apply mul_le_mul_of_nonneg_right _ dist_nonneg
  exact one_div_le_one_div_of_le (by linarith only [hp]) (by linarith only [hp])

end Metric

#print axioms inf_lip
#print axioms projection
#print axioms one_path
#print axioms paths_strong
#print axioms paths

end GNRS.Extend
