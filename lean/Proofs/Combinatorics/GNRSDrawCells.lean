import Proofs.Combinatorics.GNRSDrawCell
import Proofs.Combinatorics.GNRSDrawCoin
import Proofs.Combinatorics.GNRSDrawMixture
import Proofs.Combinatorics.GNRSDrawSum

/-!
# A centered random function on disjoint cells

At a fixed index of §9 of `Research/GNRSChangingLengths.md`, first
superpose independent cell functions. Within one cell use the weighted
bit estimates. Across its boundary the weight itself is bounded by the
distance to the other vertex. One shared masking coin, followed by
centering, gives the required term of (21).
-/

noncomputable section
namespace GNRS.Draw
open SimpleGraph Problem Trace Assembly Finset

section DisjointCells

variable {V Λ : Type*} [Fintype Λ] {T : Λ → Set V} {P : Λ → Draw V} {Q : Draw V}
  (a : Adds univ P Q) (disj : ∀ j k, j ≠ k → Disjoint (T j) (T k))
  (off : ∀ j, ∀ v ∉ T j, ∀ r, (P j).f r v = 0)

include a off in
/-- A vertex uncovered by all cells has value zero. -/
lemma Adds.outside {v : V} (hv : ∀ j, v ∉ T j) (r : Q.Ω) : Q.f r v = 0 := by
  obtain ⟨k, hk⟩ := a.point r
  rw [hk]
  exact sum_eq_zero fun i _ => off i v (hv i) _

include a disj off in
/-- On one cell the restriction of a sampled row is *one* sampled row
of the corresponding summand, for all the vertices at once. -/
lemma Adds.inside (j : Λ) (r : Q.Ω) :
    ∃ s, ∀ v ∈ T j, Q.f r v = (P j).f s v := by
  obtain ⟨k, hk⟩ := a.point r
  refine ⟨k j, ?_⟩
  intro v hv
  rw [hk]
  exact sum_eq_single_of_mem j (mem_univ _) fun i _ hi =>
    off i v (Set.disjoint_left.mp (disj j i hi.symm) hv) _

include a disj off in
/-- The expectation on such a pair is the corresponding cell expectation. -/
lemma Adds.within {j : Λ} {v z : V} (hv : v ∈ T j) (hz : z ∈ T j) :
    Q.variation v z = (P j).variation v z := by
  apply a.variation j (mem_univ _) v z
  intro i _ hi r
  have hd := Set.disjoint_left.mp (disj j i hi.symm)
  exact (off i v (hd hv) r).trans (off i z (hd hz) r).symm

end DisjointCells

/-- The centered perturbation for one experiment and one family of
cells, with the edge and disagreement constants used in (21) and (22).
Empty cells and points in no cell require no auxiliary choices. -/
theorem cells {V ι Λ : Type*} [Fintype V] [Fintype Λ]
    {G : SimpleGraph V} (gc : G.Connected) {h : V → ℝ} {len m : V → V → ℝ}
    (hm : Lengths G m)
    (T : Λ → Set V) (E : Λ → ℝ) (w : V → ℝ)
    (I : Λ → Finset ι) (x y : ι → V) (c β : ℝ)
    (hβ : 0 ≤ β)
    (disj : ∀ j k, j ≠ k → Disjoint (T j) (T k))
    (pos : ∀ j, 0 < E j)
    (diam : ∀ j, ∀ v ∈ T j, ∀ z ∈ T j, distance G m v z ≤ E j)
    (nonneg : ∀ v, 0 ≤ w v)
    (lip : ∀ v z, |w v - w z| ≤ distance G m v z)
    (cap : ∀ j, ∀ v ∈ T j, w v ≤ E j)
    (edge : ∀ j, ∀ v ∈ T j, ∀ z ∉ T j, w v ≤ distance G m v z)
    (laws : ∀ j, ∃ L : Law V, LocalLaw G (T j) h len m (I j) x y c L)
    (ends : ∀ j, ∀ i ∈ I j, x i ∈ T j ∧ y i ∈ T j ∧
      β * E j ≤ w (x i) ∧ β * E j ≤ w (y i)) :
    ∃ P : Draw V, (∀ v, P.mean v = 0) ∧
      (∀ v z, G.Adj v z → h v < h z → ∀ r, P.f r v - P.f r z ≤ 3 * distance G m v z) ∧
      (∀ v, (∀ j, v ∉ T j) → ∀ r, P.f r v = 0) ∧
      ∀ j, ∀ i ∈ I j, P.Gain (x i) (y i)
        (β * (Real.exp (-2) / 2 * c) * distance G len (x i) (y i) / 2) := by
  classical
  choose P hp using fun j =>
    single_cell hβ (pos j) (diam j) nonneg lip (cap j) (laws j) (ends j)
  obtain ⟨Q, hQ⟩ := independent_sum univ P
  have off := fun j => (hp j).off
  have inside := hQ.inside disj off
  -- In different cells, the entire departure value is controlled by
  -- the distance across the boundary.
  have far : ∀ v z, (¬ ∃ j, v ∈ T j ∧ z ∈ T j) → ∀ r, 0 ≤ Q.f r v ∧ Q.f r v ≤ distance G m v z := by
    intro v z hvz r
    by_cases hv : ∃ j, v ∈ T j
    · obtain ⟨j, hv⟩ := hv
      obtain ⟨s, hs⟩ := inside j r
      rw [hs v hv]
      have h := (hp j).range v hv s
      exact ⟨h.1, h.2.trans (edge j v hv z (fun hz => hvz ⟨j, hv, hz⟩))⟩
    · rw [hQ.outside off (not_exists.mp hv) r]
      exact ⟨le_rfl, hm.dist_nonneg gc _ _⟩
  refine ⟨Q.coin, Q.coin_mean, ?_, ?_, ?_⟩
  · intro v z e up r
    have hd := hm.dist_nonneg gc v z
    have hb : (∀ k, Q.f k v - Q.f k z ≤ distance G m v z) ∧
        Q.variation v z ≤ 2 * distance G m v z := by
      by_cases hvz : ∃ j, v ∈ T j ∧ z ∈ T j
      · obtain ⟨j, hv, hz⟩ := hvz
        refine ⟨?_, (hQ.within disj off hv hz).le.trans ((hp j).upper v hv z hz)⟩
        intro k
        obtain ⟨s, hs⟩ := inside j k
        rw [hs v hv, hs z hz]
        exact (hp j).step v hv z hz e up s
      · have h₁ := far v z hvz
        have h₂ := far z v (fun ⟨j, hz, hv⟩ => hvz ⟨j, hv, hz⟩)
        rw [hm.dist_symm gc z v] at h₂
        have h : ∀ k, |Q.f k v - Q.f k z| ≤ distance G m v z := by
          intro k
          exact abs_le.mpr ⟨by linarith only [(h₁ k).1, (h₂ k).2],
            by linarith only [(h₁ k).2, (h₂ k).1]⟩
        exact ⟨fun k => (le_abs_self _).trans (h k),
          (Q.variation_le h).trans (by linarith only [hd])⟩
    exact (Q.coin_step hd hb.1 hb.2 r).trans (by linarith only [hd])
  · intro v hv
    exact Q.coin_zero (hQ.outside off hv)
  · intro j i hi
    obtain ⟨hx, hy, _⟩ := ends j i hi
    apply (Q.coin_gain (x i) (y i)).mono
    rw [hQ.within disj off hx hy]
    exact div_le_div_of_nonneg_right ((hp j).lower i hi) (by norm_num)

#print axioms Adds.outside
#print axioms Adds.inside
#print axioms Adds.within
#print axioms cells

end GNRS.Draw
