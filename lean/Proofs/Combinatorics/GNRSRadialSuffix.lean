import Proofs.Combinatorics.GNRSRadialMetric
import Proofs.Combinatorics.GNRSRadialErosion

/-!
# From radial variation to the simultaneous suffix input

This is the tight case of Lemma 3.3 in `Papers/gnrs-article.tex`. All
changes of length take place on the given graph. Erosion uses the original
distances on the test set, since the target height need not be a contraction
for the new metric. Only the radial law of Lemma 3.1 is assumed.
-/

noncomputable section
namespace GNRS.Trace
open SimpleGraph Problem Assembly

universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {β K a : ℝ}

namespace Radial

/-- Both heights are contractions for the old metric. The exterior
and the set on which erosion is used need not cover the graph. -/
theorem geometry {D : Tight G} {Z : Set V} {H : V → ℝ}
    (F : Feasible D Z a H) (ha : a ≤ 1) (T : Set V) :
    Geometry T (distance G D.len) H D.h where
  self x _ := (lengths D).dist_zero D.connected x
  symm x _ y _ := (lengths D).dist_symm D.connected x y
  tri x _ y _ z _ := (lengths D).triangle D.connected x y z
  high x _ y _ := F.lip ha x y
  low x _ y _ := (initial D Z a).lip ha x y
  major x _ := F.major x

/-- Restrict the directed variation of the reweighted law to the
original metric. Its lower estimate loses just the factor a. The shift
in actual root distances cancels on the whole test set. -/
theorem prepared {D : Tight G} {Z T : Set V} {H : V → ℝ}
    (rad : RadialLaw G β K) (hβ : 0 ≤ β) (ha : 0 < a) (ha' : a ≤ 1)
    (F : Feasible D Z a H) (top : ∀ f, Feasible D Z a f → ∀ v, f v ≤ H v)
    (conn : (G.induce Z).Connected) (away : Disjoint T Z)
    (path : ∀ x ∈ T, ∀ y ∈ T, ∃ p : G.Walk x y, Signed.Minimizes D.len p ∧
      ∀ z ∈ p.support, z ∉ Z) :
    ∃ L : Law V, DirectedVariation L (distance G D.len) H T K ∧
      ∀ x ∈ T, ∀ y ∈ T, a * β * distance G D.len x y ≤ L.cost x y := by
  obtain ⟨o, p, shift, zero, same, desc⟩ := shifted conn ha' F top
  have exactRoot := realization D ha zero desc
  obtain ⟨L, _, _, hl, var⟩ := rad D.connected _ (modified_lengths D ha p) o
  refine ⟨L, restrict_variation var ?_, ?_⟩
  · intro x hx y hy
    rw [exactRoot, exactRoot, same x (Set.disjoint_left.mp away hx),
      same y (Set.disjoint_left.mp away hy)]
    linarith only [modified_upper F ha ha' same (path x hx y hy)]
  · intro x _ y _
    rw [mul_comm a β, mul_assoc]
    exact (mul_le_mul_of_nonneg_left (modified_lower D ha p x y) hβ).trans (hl x y)

end Radial

/-- A single law achieves all ordered suffix tests. Neither the choice
of witness nor the choice of endpoint enters the construction of the law. -/
theorem RadialLaw.suffixInput (rad : RadialLaw G β K) (hβ : 0 ≤ β) (hK : 0 < K)
    (ha : 0 < a) (ha' : a ≤ 1) :
    SuffixInput G a (a * β / (24 * K)) (a * β / (128 * K)) := by
  intro D Z T conn away path
  obtain ⟨z⟩ := conn.nonempty
  obtain ⟨H, F, top⟩ := Radial.maximal D (show Z.Nonempty from ⟨z, z.property⟩) ha'
  obtain ⟨L, var, lower⟩ := Radial.prepared rad hβ ha ha' F top conn away path
  obtain ⟨M, hm, hu, hl⟩ := Radial.erosion (Radial.geometry F ha' T) var hK lower
  refine ⟨M, fun x _ y _ => hm x y, hu, ?_⟩
  intro x hx y hy h
  exact hl x hx y hy ((min_le_left _ _).trans (F.gap h))

/-- The two constants work on every graph in the prescribed family,
independently of all choices of lengths, test subsets, and exterior. -/
theorem PlanarRadial.suffixInput (rad : PlanarRadial.{u}) (ha : 0 < a) (ha' : a ≤ 1) :
    ∃ θ c : ℝ, 0 < θ ∧ 0 < c ∧
      ∀ {W : Type u} [Fintype W] {F : SimpleGraph W}, TwoExcluded F → SuffixInput F a θ c := by
  obtain ⟨β, K, hβ, _, hK, laws⟩ := rad
  have pos : 0 < K := zero_lt_one.trans_le hK
  refine ⟨a * β / (24 * K), a * β / (128 * K), by positivity, by positivity, ?_⟩
  intro W _ F member
  exact (laws W F member).suffixInput hβ.le pos ha ha'

#print axioms Radial.geometry
#print axioms Radial.prepared
#print axioms RadialLaw.suffixInput
#print axioms PlanarRadial.suffixInput

end GNRS.Trace
