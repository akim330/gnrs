import Proofs.Combinatorics.GNRSWidthOffer

/-!
# Reservations protected through another launch

Because the selected block avoids every protected physical slot,
the new preparation, fresh refresh and lift all respect earlier
frozen slots. Their conditional estimates therefore hold in the
mixture over the incoming noise.
-/

noncomputable section
open scoped Classical
namespace GNRS.Width
open Assembly Finset Relation

variable {V : Type*} [PseudoMetricSpace V] {A B : Set V} {π : V → V}
  {H R : V → ℝ} {k m r : ℕ} {M β γ : ℝ} {C : Setup k m r M β γ}
variable {T : Room H} {Z : Deck C T} {S : Station dist H R A B π k m M β}
variable [Fintype V] {K : Type} {i j : K} {x y : V} {z : Option V} {s : ℝ}

namespace Plot
variable {P Q W : Plot K C T}

variable {locked : Finset K} {F : Trial (V → ℝ)}


namespace Offer
variable (O : P.Offer i locked F) (Z : Deck C T) (f : K → C.Index) (u : F.Ω)


theorem same_level (hj : j ∈ locked) :
    (O.child Z f u).level (f j) = Z.level (f j) := by
  funext x
  rw [Deck.level, Deck.level]
  exact congrArg (H x + ·) (congrFun
    ((O.select Z f).frozen (O.free u) (O.unselected Z f hj)) x)

theorem same_mass (hj : j ∈ locked) (x : V) :
    ((O.child Z f u).law (f j)).oneMass x = (Z.law (f j)).oneMass x := by
  rw [((O.child Z f u).sweep _).oneMass, (Z.sweep _).oneMass, O.same_level Z f u hj]

theorem marked (hj : j ∈ locked) (h : P.Soft j x) :
    x ∈ (O.launch.play Z f).mark (f j) := by
  intro u
  have hx := (h (O.child Z f u) (O.names Z f)).1
  rw [O.there Z f hj] at hx
  dsimp only [lifted, Stage.lift]
  rw [ite_eq_right (O.unselected Z f hj)]
  exact hx

theorem keeps (hj : j ∈ locked) : P.Keeps O.launch j := by
  constructor
  · intro x h Z f
    refine ⟨O.marked Z f hj h, Stage.mix_center (O.restored Z f) ?_⟩
    intro u
    have cen := (h (O.child Z f u) (O.names Z f)).2
    rw [O.there Z f hj, O.same_mass Z f u hj] at cen
    exact (cen.bind (fresh_preserves _ _ _)).replace (O.unselected Z f hj) _ _
  · intro B x z h
    refine ⟨h.1, fun Z f d size clear => Estimate.mix (O.restored Z f) ?_⟩
    intro u
    have lower := h.2 (O.child Z f u) (O.names Z f) d size
    rw [O.there Z f hj, O.same_level Z f u hj] at lower
    apply Estimate.lift _ (O.legal Z f u).compare_all
    exact (lower clear).bind (fresh_conserves _ _ _)

theorem fixed_at (hj : j ∈ locked) (h : P.Fixed j x) :
    (O.lifted Z f u).trial.All fun L => (L (f j)).oneMass x = (Z.law (f j)).oneMass x := by
  have old := (h (O.child Z f u) (O.names Z f)).2
  rw [O.there Z f hj, O.same_mass Z f u hj] at old
  intro a
  change (replace _ (O.select Z f).slots Z.law ((O.tested Z f u).trial.val a) (f j)).oneMass x = _
  rw [untouched (O.unselected Z f hj)]
  suffices (O.tested Z f u).trial.All
      (fun L => (L (f j)).oneMass x = (Z.law (f j)).oneMass x) from this a
  apply Trial.bind_all
  intro v
  apply fresh_all
  intro w _
  rw [put_else (O.distinct Z f hj)]
  exact old v

theorem holds (hj : j ∈ locked) : P.Holds O.launch j := by
  refine ⟨O.keeps hj, ?_⟩
  intro x h Z f
  refine ⟨O.marked Z f hj h.soft, ?_⟩
  rintro ⟨u,a⟩
  exact O.fixed_at Z f u hj h a

#print axioms same_level
#print axioms same_mass
#print axioms marked
#print axioms keeps
#print axioms fixed_at
#print axioms holds

end Offer
end Plot
end GNRS.Width
