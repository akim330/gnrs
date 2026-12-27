import Proofs.Combinatorics.GNRSAssemblyLimit
import Proofs.Combinatorics.GNRSAssemblyReweight

/-!
# Testing the prescribed-height property on a clique minor

Choose one representative in each branch and label all vertices of the
host by branch indices. Pull back a finite pseudometric along this
labeling and add a small positive price per edge. No walk can undercut
the prescribed distances, even through vertices outside every branch.
Connectivity inside each branch and one crossing edge per distinct pair
give a uniform additive error in the other direction.
-/

noncomputable section
open scoped Classical
namespace GNRS.Assembly
open SimpleGraph Problem

/-- A branch costs at most its unit-length intrinsic distance times the
common price of its edges. Compare along an intrinsic shortest walk. -/
private lemma branch_cost {V : Type*} [Fintype V] {G : SimpleGraph V}
    {l : V → V → ℝ} (gc : G.Connected) (hl : Lengths G l)
    (B : Set V) (hc : (G.induce B).Connected) {δ : ℝ} (hδ : 0 < δ)
    (edge : ∀ u ∈ B, ∀ v ∈ B, l u v = δ) (x y : B) :
    distance G l x.val y.val ≤ distance (G.induce B) (fun _ _ => 1) x y * δ := by
  have unit : Lengths (G.induce B) (fun _ _ => 1) :=
    ⟨fun _ _ _ => one_pos, fun _ _ _ => rfl⟩
  obtain ⟨p,hp⟩ := unit.shortest hc x y
  rw [← div_le_iff₀ hδ, distance_eq hp]
  apply along_walk (d := fun a b : B => distance G l a.val b.val / δ) _ _ _ p
  · intro a
    rw [hl.dist_zero gc, zero_div]
  · intro a b c
    rw [← add_div]
    exact div_le_div_of_nonneg_right (hl.triangle gc _ _ _) hδ.le
  · intro a b e
    rw [div_le_iff₀ hδ, one_mul]
    exact (hl.dist_le_edge gc (show G.Adj a.val b.val from e)).trans_eq
      (edge _ a.property _ b.property)

/-- Every pseudometric on the vertices of a clique minor admits finite
laws realizing the prescribed height differences, with the original
lower factor and arbitrarily small additive error in the upper bound. -/
theorem model_approx {V X : Type*} [Fintype V] [Fintype X] [Nonempty X]
    {G : SimpleGraph V} {β : ℝ}
    (core : Problem.Prescribed G β) (hb : 0 < β)
    (model : Problem.Minor (⊤ : SimpleGraph X) G)
    (d : X → X → ℝ) (h : X → ℝ) (diag : ∀ x, d x x = 0)
    (symm : ∀ x y, d x y = d y x) (tri : ∀ x y z, d x z ≤ d x y + d y z)
    (hcon : ∀ x y, |h x - h y| ≤ d x y) (ε : ℝ) (he : 0 < ε) :
    ∃ L : Law X, (∀ x y, L.oneMass x - L.oneMass y = h x - h y) ∧
      ∀ x y, β * d x y ≤ L.cost x y ∧ L.cost x y ≤ d x y + ε := by
  obtain ⟨B, hc, hd, ht⟩ := model
  -- Outside the union of the branches the choice of label is arbitrary.
  let label (v : V) := if hv : ∃ i, v ∈ B i then hv.choose else Classical.arbitrary X
  have lab (i : X) (v : V) (hv : v ∈ B i) : label v = i := by
    have ex : ∃ j, v ∈ B j := ⟨i,hv⟩
    rw [show label v = ex.choose from dite_eq_left ex]
    by_contra ne
    exact Set.disjoint_left.mp (hd _ _ ne) ex.choose_spec hv
  let rep (i : X) := Classical.choice (hc i).nonempty
  have left (i : X) : label (rep i).val = i := lab _ _ (rep i).property
  -- Budget for two internal walks and one crossing, simultaneously for
  -- all pairs of labels.
  let f (t : Σ i, B i × B i) :=
    distance (G.induce (B t.1)) (fun _ _ => 1) t.2.1 t.2.2
  obtain ⟨R,hR⟩ := (Set.finite_range f).bddAbove
  let M := max 0 R
  have hM : 0 ≤ M := le_max_left _ _
  have hden : 0 < 2 * M + 1 := by positivity
  let δ := ε / (2 * M + 1)
  have hδ : 0 < δ := div_pos he hden
  have budget : δ * (2 * M + 1) = ε := div_mul_cancel₀ _ hden.ne'
  let l (x y : V) := d (label x) (label y) + δ
  have hl : Lengths G l := by
    constructor
    · intro x y _
      exact add_pos_of_nonneg_of_pos ((abs_nonneg _).trans (hcon _ _)) hδ
    · intro x y _
      exact congrArg (· + δ) (symm _ _)
  -- Pulling back the metric prevents shortcuts outside the branches.
  have lower (x y : V) : d (label x) (label y) ≤ distance G l x y := by
    obtain ⟨p,hp⟩ := hl.shortest core.1 x y
    rw [distance_eq hp]
    exact along_walk (d := fun a b => d (label a) (label b))
      (fun _ => diag _) (fun _ _ _ => tri _ _ _) (fun _ _ _ => le_add_of_nonneg_right hδ.le) p
  have inside (i : X) (x y : B i) : distance G l x.val y.val ≤ M * δ := by
    refine (branch_cost core.1 hl (B i) (hc i) hδ ?_ x y).trans ?_
    · intro u hu v hv
      simp only [l, lab i u hu, lab i v hv, diag, zero_add]
    · exact mul_le_mul_of_nonneg_right
        ((hR (Set.mem_range_self (f := f) ⟨i,x,y⟩)).trans (le_max_right _ _)) hδ.le
  have upper (i j : X) : distance G l (rep i).val (rep j).val ≤ d i j + ε := by
    by_cases ne : i = j
    · subst j
      rw [hl.dist_zero core.1, diag, zero_add]
      exact he.le
    obtain ⟨v,hv,w,hw,e⟩ := ht i j ((top_adj _ _).mpr ne)
    have cross := hl.dist_le_edge core.1 e
    simp only [l, lab i v hv, lab j w hw] at cross
    linarith only [budget, cross, inside i (rep i) ⟨v,hv⟩, inside j ⟨w,hw⟩ (rep j),
      hl.triangle core.1 (rep i).val v (rep j).val, hl.triangle core.1 v w (rep j).val]
  -- The pulled-back height is contractive on the whole reweighted host.
  -- Restriction to representatives preserves its differences exactly.
  obtain ⟨L,hm,hcst⟩ := core.2 l hl (h ∘ label)
    (fun x y => (hcon _ _).trans (lower x y))
  refine ⟨L.columns (fun i => (rep i).val), ?_, ?_⟩
  · intro i j
    have e := hm (rep i).val (rep j).val
    rw [Function.comp_apply, Function.comp_apply, left, left] at e
    exact e
  · intro i j
    have lo := lower (rep i).val (rep j).val
    rw [left, left] at lo
    obtain ⟨a,b⟩ := hcst (rep i).val (rep j).val
    exact ⟨(mul_le_mul_of_nonneg_left lo hb.le).trans a, b.trans (upper i j)⟩

/-- Every finite pseudometric on the labels of a clique model inherits
the original height factor. Compactness removes the additive upper error
before applying the saturation identity to a tight pair. -/
theorem on_clique_model {V X : Type*} [Fintype V] [Fintype X]
    {G : SimpleGraph V} {β : ℝ} (core : Prescribed G β) (hb : 0 < β)
    (model : Minor (⊤ : SimpleGraph X) G)
    (d : X → X → ℝ) (h : X → ℝ) (diag : ∀ x, d x x = 0)
    (symm : ∀ x y, d x y = d y x) (tri : ∀ x y z, d x z ≤ d x y + d y z)
    (hcon : ∀ x y, |h x - h y| ≤ d x y) : HeightLaw d h β := by
  rcases isEmpty_or_nonempty X with empty | inhabited
  · let L : Law X := ⟨Empty, inferInstance, fun _ => 0, fun _ => le_rfl, fun _ _ => false⟩
    exact ⟨L,fun x => isEmptyElim x,fun x => isEmptyElim x⟩
  exact HeightLaw.of_approx (model_approx core hb model d h diag symm tri hcon)

#print axioms branch_cost
#print axioms model_approx
#print axioms on_clique_model

end GNRS.Assembly
