import Proofs.Combinatorics.GNRSRadialLaw

/-!
# Prescribed heights and the GNRS target

These are the interfaces for `def:height`, `thm:planar` and the
minor-free reduction in `Papers/gnrs-article.tex`. Keep the numerical
range of a uniform factor outside the pointwise property to make
weakening a factor straightforward. The connected and componentwise
forms are separate so that no distances are taken between components.
-/

noncomputable section
namespace GNRS.Problem
open SimpleGraph Assembly

universe u v
variable {V : Type u} {G : SimpleGraph V} {c c' : ℝ} {k : ℕ}

/-- The connected case of the prescribed-height property. The requested
factor is fixed before any lengths or contraction are supplied. -/
def Prescribed (G : SimpleGraph V) (c : ℝ) : Prop :=
  G.Connected ∧ ∀ (l : V → V → ℝ), Lengths G l →
    ∀ h : V → ℝ, (∀ x y, |h x - h y| ≤ distance G l x y) →
    ∃ L : Law V, (∀ x y, L.oneMass x - L.oneMass y = h x - h y) ∧
      ∀ x y, c * distance G l x y ≤ L.cost x y ∧ L.cost x y ≤ distance G l x y

/-- Intrinsic metric on each connected component of an arbitrary graph. -/
def Componentwise (G : SimpleGraph V) (c : ℝ) : Prop :=
  ∀ C : G.ConnectedComponent, Prescribed (G.induce C.supp) c

/-- Uniformity over the two forbidden minor input class. -/
def PlanarHeight : Prop :=
  ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ (W : Type u) [Fintype W] (F : SimpleGraph W),
    F.Connected → Trace.TwoExcluded F → Prescribed F c

/-- The stronger height assertion for every connected host excluding the
given clique. A disconnected host can be handled one component at a time. -/
def UniformHeight (k : ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ (W : Type u) [Fintype W] (F : SimpleGraph W),
    F.Connected → ¬ Minor (⊤ : SimpleGraph (Fin k)) F → Prescribed F c

/-- The independent structural implication. No existence proof for
the planar input is part of this proposition. -/
def PlanarReduction : Prop := PlanarHeight.{u} → ∀ k, UniformHeight.{u} k

theorem Prescribed.weaken [Fintype V] (hp : Prescribed G c) (h : c' ≤ c) :
    Prescribed G c' := by
  refine ⟨hp.1, ?_⟩
  intro l hl f hf
  obtain ⟨L,hm,hd⟩ := hp.2 l hl f hf
  exact ⟨L,hm,fun x y =>
    ⟨(mul_le_mul_of_nonneg_right h (hl.dist_nonneg hp.1 x y)).trans (hd x y).1,
      (hd x y).2⟩⟩

/-- Taking height zero suffices for the original undirected target.
A reduced length function is a special case of the allowed weights. -/
theorem uniformCuts_of_height (hh : UniformHeight.{u} k) : UniformCuts.{u} k := by
  obtain ⟨c,hc,_,h⟩ := hh
  refine ⟨c,hc,?_⟩
  intro W _ F gc ex l hl ht
  obtain ⟨L,_,hd⟩ := (h W F gc ex).2 l hl (fun _ => 0) (fun x y => by
    rw [sub_zero,abs_zero]
    exact hl.dist_nonneg gc x y)
  rw [ht] at hd
  exact ⟨L,fun x y => (hd x y).1,fun x y _ => (hd x y).2⟩

theorem conjecture_of_height (h : ∀ k, UniformHeight.{u} k) : Conjecture.{u,v} :=
  conjecture_of_uniformCuts (fun k => uniformCuts_of_height (h k))

/-- Combining the two independent targets would settle GNRS in the
exact graph and finite-dimensional metric formulation. -/
theorem conjecture_of_planar_reduction (hp : PlanarHeight.{u}) (hr : PlanarReduction.{u}) :
    Conjecture.{u,v} := conjecture_of_height (hr hp)

#print axioms Prescribed
#print axioms Componentwise
#print axioms PlanarHeight
#print axioms UniformHeight
#print axioms PlanarReduction
#print axioms Prescribed.weaken
#print axioms uniformCuts_of_height
#print axioms conjecture_of_height
#print axioms conjecture_of_planar_reduction

end GNRS.Problem
