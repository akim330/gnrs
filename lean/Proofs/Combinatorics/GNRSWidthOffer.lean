import Proofs.Combinatorics.GNRSWidthRenew

/-!
# A fresh reservation on a subtree

Its new slot is selected using only incoming data. Each noise
outcome then supplies a legal list to the subtree. In the reverse
direction we refresh the designated plus slot, lift the selected
block, and average these lifted assignments. The resulting
procedure has the original deterministic interface.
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


/-- Geometry and coefficients for one fresh launch. -/
structure Offer (P : Plot K C T) (i : K) (locked : Finset K) (F : Trial (V → ℝ)) where
  cap : locked.card ≤ r
  fresh : i ∉ locked
  anchors : Set V
  scales : V → ℝ
  pin : V → V
  station : Station dist H scales anchors P.face pin k m M β
  free : F.All (Free dist P.face)


namespace Offer
variable (O : P.Offer i locked F) (Z : Deck C T) (f : K → C.Index) (u : F.Ω)


/-- Selected independently of the upcoming fresh coefficient. -/
def select : Plan Z O.station :=
  Classical.choose (Z.plan O.station (locked.image f) (card_image_le.trans O.cap))

theorem unselected (hj : j ∈ locked) : f j ∉ (O.select Z f).slots := by
  have off := Classical.choose_spec (Z.plan O.station (locked.image f) (card_image_le.trans O.cap))
  exact fun h => disjoint_left.mp off h (mem_image_of_mem _ hj)

theorem distinct (hj : j ∈ locked) : f j ≠ (O.select Z f).plus :=
  fun e => O.unselected Z f hj (e.symm ▸ (O.select Z f).plus_mem)

/-- New physical assignment of the geometric names. -/
def names := Function.update f i (O.select Z f).plus

theorem here : O.names Z f i = (O.select Z f).plus := by simp [names]

theorem there (hj : j ∈ locked) : O.names Z f j = f j :=
  Function.update_of_ne (fun e : j = i => O.fresh (e ▸ hj)) _ _

/-- Incoming list of the subtree for this realization. -/
def child := (O.select Z f).commit (O.free u)

/-- Returned subtree stage. -/
def result := P.play (O.child Z f u) (O.names Z f)

/-- Test the plus slot immediately before the lift. -/
def tested := (O.result Z f u).refresh (O.select Z f).plus

theorem legal : (O.tested Z f u).CanLift (O.select Z f).slots Z.law :=
  (O.select Z f).canLift (O.free u) (P.ok _ _).face (P.ok _ _).ref

/-- A stage with the prescribed incoming interface again. -/
def lifted := Stage.lift (O.legal Z f u)

theorem restored : (O.lifted Z f u).Interface P.region P.face Z.law :=
  ⟨(P.ok _ _).region, (P.ok _ _).face, rfl⟩

/-- Integrate the noise draw at this station. -/
def launch : Plot K C T where
  region := P.region
  face := P.face
  play Z f := Stage.mix F (O.lifted Z f) (O.restored Z f)
  ok _ _ := ⟨rfl,rfl,rfl⟩

theorem passes : P.Passes O.launch := by
  refine ⟨Set.Subset.refl _, ?_, ?_⟩
  · intro x y h Z f
    exact fun u => h (O.child Z f u) (O.names Z f)
  · intro x z s h
    refine ⟨h.1, fun Z f => Estimate.mix (O.restored Z f) ?_⟩
    intro u
    apply Estimate.lift _ (O.legal Z f u).compare_all
    exact (h.2 (O.child Z f u) (O.names Z f)).bind (fresh_conserves _ _ _)

#print axioms Offer
#print axioms select
#print axioms unselected
#print axioms distinct
#print axioms names
#print axioms here
#print axioms there
#print axioms child
#print axioms result
#print axioms tested
#print axioms legal
#print axioms lifted
#print axioms restored
#print axioms launch
#print axioms passes

end Offer
end Plot
end GNRS.Width
