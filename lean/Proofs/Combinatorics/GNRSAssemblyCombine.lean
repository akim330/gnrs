import Proofs.Combinatorics.GNRSAssemblyMetric
import Proofs.Combinatorics.GNRSAssemblyScheduleActive
import Proofs.Combinatorics.RadialEdge

/-!
# Combining the common-bag and separator estimates

The final argument of §8 in `Papers/gnrs-article.tex`. The lowest common
ancestor can be taken for *any* two chosen occurrences. Its immediate
children on the two branches supply the two separating adhesions.
Each endpoint moves at most once, irrespective of the depth.
-/

noncomputable section
namespace GNRS.Assembly
open SimpleGraph Problem Relation

variable {V : Type*} {G : SimpleGraph V} {n : ℕ} {T : Decomposition G n}
  {i j a : Fin (n+1)} {x y : V} {d l : V → V → ℝ} {h : V → ℝ}
  {R P E : Law V} {γ ε ω c C : ℝ}

/-- The common prescription and upper bound on one of the three laws. -/
structure Fits (d : V → V → ℝ) (h : V → ℝ) (L : Law V) : Prop where
  height : ∀ x y, L.oneMass x - L.oneMass y = h x - h y
  upper : ∀ x y, L.cost x y ≤ d x y

namespace Decomposition

/-- The separator estimate is needed only across a single tree edge.
The witness in the adhesion need not be chosen consistently for different
pairs. -/
def Separates (T : Decomposition G n) (d : V → V → ℝ) (E : Law V) (C : ℝ) : Prop :=
  ∀ ⦃i j a⦄, T.Below i a → ¬ T.Below j a →
    ∀ x ∈ T.bag i, ∀ y ∈ T.bag j, ∃ u ∈ T.input a, d x u ≤ C * E.cost x y

/-- A common ancestor with maximal index is the lowest common ancestor,
since any step to a child strictly increases the index. -/
theorem common_ancestor (T : Decomposition G n) (i j : Fin (n+1)) :
    ∃ a, T.Below i a ∧ T.Below j a ∧ ∀ b, T.Below i b → T.Below j b → b ≤ a := by
  classical
  let S := Finset.univ.filter fun b => T.Below i b ∧ T.Below j b
  have hS : S.Nonempty :=
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, T.below_root _, T.below_root _⟩⟩
  obtain ⟨a,ha,hm⟩ := S.exists_max_image id hS
  obtain ⟨hi,hj⟩ := (Finset.mem_filter.mp ha).2
  exact ⟨a, hi, hj, fun b hb hc => hm b (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb,hc⟩)⟩

/-- Either the occurrence is already at the common ancestor, or the
last upward step supplies the separating edge into that ancestor. -/
private lemma reach (sep : T.Separates d E C) (diag : ∀ v, d v v = 0)
    (hC : 0 ≤ C) (hi : T.Below i a)
    (last : ∀ b, T.Below i b → T.Below j b → b ≤ a)
    (hx : x ∈ T.bag i) (hy : y ∈ T.bag j) :
    ∃ u ∈ T.bag a, d x u ≤ C * E.cost x y := by
  rcases ReflTransGen.cases_tail hi with rfl | ⟨b,hb,ne,rfl⟩
  · exact ⟨x,hx,(diag x).le.trans (mul_nonneg hC (E.nonneg x y))⟩
  · have out : ¬ T.Below j b := fun h => (T.earlier b ne).not_ge (last b hb h)
    obtain ⟨u,hu,bound⟩ := sep hb out x hx y hy
    exact ⟨u,((input_iff ne).mp hu).2,bound⟩

/-- Move both endpoints to a single bag. No assumption on the
intersection of the two selected bags is required. -/
theorem representatives (sep : T.Separates d E C) (diag : ∀ v, d v v = 0)
    (hC : 0 ≤ C) (x y : V) :
    ∃ a, ∃ u ∈ T.bag a, ∃ v ∈ T.bag a,
      d x u ≤ C * E.cost x y ∧ d y v ≤ C * E.cost x y := by
  obtain ⟨i,hx⟩ := T.cover x
  obtain ⟨j,hy⟩ := T.cover y
  obtain ⟨a,hi,hj,last⟩ := T.common_ancestor i j
  obtain ⟨u,hu,du⟩ := reach sep diag hC hi last hx hy
  obtain ⟨v,hv,dv⟩ := reach sep diag hC hj (fun b h₁ h₂ => last b h₂ h₁) hy hx
  rw [E.symm y x] at dv
  exact ⟨a,u,hu,v,hv,du,dv⟩

/-- Pay twice the movement in the sum of the two common-bag metrics.
The additional factor `c` accounts for shortening the original pair. -/
theorem via_bag [Fintype V] (gc : G.Connected) (hl : Lengths G l)
    (hc : 0 ≤ c) (hC : 0 ≤ C)
    (upper : ∀ x y, R.cost x y ≤ 2 * distance G l x y)
    (localBound : ∀ i, ∀ x ∈ T.bag i, ∀ y ∈ T.bag i, c * distance G l x y ≤ R.cost x y)
    (sep : T.Separates (distance G l) E C) (x y : V) :
    c * distance G l x y ≤ R.cost x y + 2 * (c+2) * C * E.cost x y := by
  obtain ⟨a,u,hu,v,hv,dx,dy⟩ := representatives sep (hl.dist_zero gc) hC x y
  have path : distance G l x y ≤ distance G l x u + distance G l u v + distance G l y v := by
    rw [hl.dist_symm gc y v]
    exact (hl.triangle gc x v y).trans (add_le_add_left (hl.triangle gc x u v) _)
  have charge : R.cost u v ≤ 2 * distance G l x u + R.cost x y + 2 * distance G l y v := by
    rw [hl.dist_symm gc x u]
    exact (R.triangle u y v).trans (add_le_add
      ((R.triangle u x y).trans (add_le_add_left (upper u x) _)) (upper y v))
  linarith only [mul_le_mul_of_nonneg_left path hc, localBound a u hu v hv, charge,
    mul_le_mul_of_nonneg_left (add_le_add dx dy) (show 0 ≤ c + 2 by positivity)]

end Decomposition

/-- Lower factor in the final display of §8. -/
def factor (c C : ℝ) : ℝ := c / (3 * max 1 (2 * (c+2) * C))

theorem factor_range (hc : 0 < c) (hC : 1 ≤ C) : 0 < factor c C ∧ factor c C ≤ 1 := by
  have h1 : 0 < max 1 (2 * (c+2) * C) := lt_max_of_lt_left zero_lt_one
  unfold factor
  refine ⟨by positivity, (div_le_iff₀ (by positivity)).mpr ?_⟩
  have step := le_mul_of_one_le_right (show 0 ≤ 2 * (c+2) by positivity) hC
  linarith only [hc,step,le_max_right (1:ℝ) (2 * (c+2) * C)]

/-- Normalize a sum of three laws. The one-mass calculation retains
the orientation, even on constant rows. -/
theorem average_three (hr : Fits d h R) (hp : Fits d h P) (he : Fits d h E)
    (lower : ∀ x y, c * d x y ≤ (R.plus P).cost x y + 2 * (c+2) * C * E.cost x y) :
    HeightLaw d h (factor c C) := by
  let F := R.plus P
  let S := F.plus E
  have mass (x : V) : S.oneMass x = R.oneMass x + P.oneMass x + E.oneMass x := by
    change RadialEdge.level (F.plus E) x = _
    rw [RadialEdge.level_plus, show RadialEdge.level F x = _ from RadialEdge.level_plus R P x]
    rfl
  have norm (x : V) : (S.scale (1/3) (by norm_num)).oneMass x = 1/3 * S.oneMass x := by
    simp only [Law.oneMass, Law.scale, Finset.mul_sum, mul_ite, mul_zero]
    rfl
  refine ⟨S.scale (1/3) (by norm_num), ?_, ?_⟩
  · intro x y
    rw [norm,norm,mass,mass]
    linarith only [hr.height x y, hp.height x y, he.height x y]
  intro x y
  rw [Law.scale_cost]
  constructor
  · let D := max 1 (2 * (c+2) * C)
    have hd : 0 < D := lt_max_of_lt_left zero_lt_one
    rw [factor, div_mul_eq_mul_div]
    apply (div_le_iff₀ (mul_pos (by norm_num : (0:ℝ) < 3) hd)).mpr
    have a : F.cost x y ≤ D * F.cost x y :=
      le_mul_of_one_le_left (F.nonneg x y) (le_max_left ..)
    have b := mul_le_mul_of_nonneg_right (le_max_right (1:ℝ) (2 * (c+2) * C)) (E.nonneg x y)
    change c * d x y ≤ 1/3 * (F.plus E).cost x y * (3 * D)
    rw [Law.plus_cost]
    apply (lower x y).trans
    convert add_le_add a b using 1
    change _ = D * F.cost x y + D * E.cost x y
    ring
  · simp only [S, F, Law.plus_cost]
    linarith only [hr.upper x y,hp.upper x y,he.upper x y]

/-- End of the assembly argument, given the three nonexpanding height
laws with the direct, active-run and separator estimates. -/
theorem combine [Fintype V] (gc : G.Connected) (hl : Lengths G l)
    (hγ : 0 < γ) (hω : 0 < ω) (tiny : ε ≤ 1/8) (margin : ε ≤ γ/8) (hC : 1 ≤ C)
    (hr : Fits (distance G l) h R) (hp : Fits (distance G l) h P) (he : Fits (distance G l) h E)
    (direct : T.Direct (distance G l) R.cost γ)
    (frozen : T.Frozen (distance G l) P.cost ε ω)
    (sep : T.Separates (distance G l) E C) :
    HeightLaw (distance G l) h (factor (min (γ/4) ω) C) := by
  have upper (x y) : (R.plus P).cost x y ≤ 2 * distance G l x y := by
    rw [Law.plus_cost, two_mul]
    exact add_le_add (hr.upper x y) (hp.upper x y)
  exact average_three hr hp he (Decomposition.via_bag gc hl (by positivity)
    (zero_le_one.trans hC) upper
    (T.common_cost (geodesic_distance hl gc) hγ.le tiny margin hr.upper direct frozen) sep)

#print axioms Decomposition.common_ancestor
#print axioms Decomposition.representatives
#print axioms Decomposition.via_bag
#print axioms factor_range
#print axioms average_three
#print axioms combine
end GNRS.Assembly
