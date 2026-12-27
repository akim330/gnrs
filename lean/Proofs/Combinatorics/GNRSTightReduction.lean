import Proofs.Combinatorics.GNRSTightDistance
import Proofs.Combinatorics.GNRSTightScale
import Proofs.Combinatorics.GNRSRealMinor
import Proofs.Combinatorics.GNRSLocalInput

/-!
# Arbitrary weighted graphs and arbitrary prescribed heights

Implement the reduction from `eq:height` to the tight case of
`eq:goal` of `Papers/gnrs-article.tex`. First split every nontight
edge as in §1 of `Research/GNRSChangingLengths.md`, then dilate by a
positive constant to normalize all distances of distinct vertices.
The graph on which the radial input is needed is a subdivision of
this first subdivision. No general excluded-minor radial assertion
is used. A family closed under subdivisions can supply this input
on just its own members.
-/

noncomputable section
namespace GNRS.Trace
open SimpleGraph Problem Assembly

universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}
  {k : ℕ} {a θ cS c : ℝ}

/-- The tight normalized theorem to be applied after splitting. Only
the subdivisions of the given realization need the radial criterion. -/
def NormalizedHeight (k : ℕ) (a θ cS c : ℝ) : Prop :=
  ∀ (W : Type u) [Fintype W] (F : SimpleGraph W) (T : Tight F),
    ¬ Minor (⊤ : SimpleGraph (Fin k)) F →
    (∀ x y, x ≠ y → 1 ≤ distance F T.len x y) →
    (∀ S : Finset T.Point, (∀ v, T.network.pt v ∈ S) →
      SuffixInput (T.subdivision S) a θ cS) →
    ∃ L : Law W, (∀ v z, L.oneMass v - L.oneMass z = T.h v - T.h z) ∧
      ∀ v z, c * distance F T.len v z ≤ L.cost v z ∧ L.cost v z ≤ distance F T.len v z

/-- No restriction on the metric scale remains after undoing the
positive dilation. The hypothesis permits any subdivision and any
realization of this underlying graph. -/
theorem unnormalized_height (norm : NormalizedHeight.{u} k a θ cS c)
    (T : Tight G) (ex : ¬ Minor (⊤ : SimpleGraph (Fin k)) G)
    (rad : ∀ (U : Tight G) (S : Finset U.Point), (∀ v, U.network.pt v ∈ S) →
      SuffixInput (U.subdivision S) a θ cS) :
    ∃ L : Law V, (∀ v z, L.oneMass v - L.oneMass z = T.h v - T.h z) ∧
      ∀ v z, c * distance G T.len v z ≤ L.cost v z ∧ L.cost v z ≤ distance G T.len v z := by
  obtain ⟨r, hr, hd⟩ := T.normalize
  obtain ⟨L, hm, hl⟩ := norm V G (T.dilate r hr) ex hd (rad _)
  exact T.unscale r hr L hm hl

/-- Restrict a single law of the tightened graph to all original
vertices. Both the one-mass and cost identities are preserved. -/
theorem WeightedHeight.restrict_law (A : WeightedHeight G) (T : Tight G)
    (L : Law (T.cutMesh A.loose))
    (hm : ∀ v z, L.oneMass v - L.oneMass z = (A.tightened T).h v - (A.tightened T).h z)
    (hd : ∀ v z, c * distance (T.subdivision (T.cutMesh A.loose)) (A.tightened T).len v z ≤
      L.cost v z ∧ L.cost v z ≤
        distance (T.subdivision (T.cutMesh A.loose)) (A.tightened T).len v z) :
    ∃ M : Law V, (∀ v z, M.oneMass v - M.oneMass z = A.h v - A.h z) ∧
      ∀ v z, c * distance G A.len v z ≤ M.cost v z ∧ M.cost v z ≤ distance G A.len v z := by
  refine ⟨L.pullback (T.cutVertex A.loose), ?_, ?_⟩
  · intro v z
    exact hm _ _
  · intro v z
    have h := hd (T.cutVertex A.loose v) (T.cutVertex A.loose z)
    rw [A.distance_preserved T] at h
    exact h

/-- The full contraction and edge-length quantifiers of `eq:height`.
The radial criterion is only needed on graphs obtained from the input
by two successive subdivisions. The two choices of lengths are completely
independent, so arbitrary reassignment after the split is allowed. -/
theorem arbitrary_height (hk : 4 ≤ k) (norm : NormalizedHeight.{u} k a θ cS c)
    (G : SimpleGraph V) (gc : G.Connected) (ex : ¬ Minor (⊤ : SimpleGraph (Fin k)) G)
    (rad : ∀ (U : Tight G) (M : Finset U.Point), (∀ v, U.network.pt v ∈ M) →
      ∀ (T : Tight (U.subdivision M)) (S : Finset T.Point), (∀ v, T.network.pt v ∈ S) →
        SuffixInput (T.subdivision S) a θ cS)
    (len : V → V → ℝ) (hl : Lengths G len) (h : V → ℝ)
    (hh : ∀ v z, |h v - h z| ≤ distance G len v z) :
    ∃ L : Law V, (∀ v z, L.oneMass v - L.oneMass z = h v - h z) ∧
      ∀ v z, c * distance G len v z ≤ L.cost v z ∧ L.cost v z ≤ distance G len v z := by
  let A : WeightedHeight G := ⟨gc, len, hl, h, hh⟩
  let U := A.chart
  let M := U.cutMesh A.loose
  obtain ⟨L, hm, hd⟩ := unnormalized_height norm (A.tightened U)
    (U.sub_excludes M hk ex) (rad U M (U.cut_mem A.loose))
  exact A.restrict_law U L hm hd

/-- Apply the result on any family closed under subdivisions. The only
radial-law assumption concerns members of that family. -/
theorem arbitrary_height_of_family (hk : 4 ≤ k) (norm : NormalizedHeight.{u} k a θ cS c)
    (P : ∀ {W : Type u}, SimpleGraph W → Prop)
    (closed : ∀ {W : Type u} [Fintype W] {F : SimpleGraph W}, P F →
      ∀ (T : Tight F) (S : Finset T.Point), (∀ v, T.network.pt v ∈ S) → P (T.subdivision S))
    (rad : ∀ {W : Type u} [Fintype W] {F : SimpleGraph W}, P F → SuffixInput F a θ cS)
    (G : SimpleGraph V) (gc : G.Connected) (ex : ¬ Minor (⊤ : SimpleGraph (Fin k)) G)
    (member : P G) (len : V → V → ℝ) (hl : Lengths G len) (h : V → ℝ)
    (hh : ∀ v z, |h v - h z| ≤ distance G len v z) :
    ∃ L : Law V, (∀ v z, L.oneMass v - L.oneMass z = h v - h z) ∧
      ∀ v z, c * distance G len v z ≤ L.cost v z ∧ L.cost v z ≤ distance G len v z :=
  arbitrary_height hk norm G gc ex
    (fun U M hm T S hs => rad (closed (closed member U M hm) T S hs)) len hl h hh

#print axioms unnormalized_height
#print axioms WeightedHeight.restrict_law
#print axioms arbitrary_height
#print axioms arbitrary_height_of_family

end GNRS.Trace
