import Proofs.Combinatorics.GNRSWidthMix

/-!
# Passing a one-point estimate through a branch

Below the branch at which the comparison point first appears,
the lower estimate is uniform in an unknown scalar offset. Upon
adjoining its branch the same lower bound holds for a difference
of column masses. We use one statement for both portions of the
path so that intervening transitions can be treated uniformly.
-/

noncomputable section
open scoped Classical
namespace GNRS.Width
open Assembly Finset

variable {V : Type*} {I : Type} [Fintype I] {P Q : Trial (I → Law V)}
  {x y : V} {z : Option V} {g : ℝ} {R : Set V}


/-- All requested points are present. -/
def Present (R : Set V) (x : V) (z : Option V) :=
  x ∈ R ∧ ∀ y, z = some y → y ∈ R

theorem Present.mono {S : Set V} (h : Present R x z) (sub : R ⊆ S) : Present S x z :=
  ⟨sub h.1, fun y e => sub (h.2 y e)⟩

/-- One column, or the difference of two columns after the fork. -/
def reading (x : V) (z : Option V) (B : I → Law V) :=
  z.elim (total B x) fun y => total B x - total B y

/-- Uniform-offset lower bound. -/
def Estimate (P : Trial (I → Law V)) (x : V) (z : Option V) (g : ℝ) :=
  ∀ t : ℝ, g ≤ P.E (fun B => |t + reading x z B|)

namespace Estimate

theorem bind (h : Estimate P x z g) {F : (I → Law V) → Trial (I → Law V)}
    (con : Conserves P F) : Estimate (P.bind F) x z g := by
  cases z with
  | none => exact Spread.bind h con
  | some y => exact Separate.bind h con

theorem left [Fintype V] {K : Fork I V} (h : Estimate P x z g) (ready : K.Ready P Q)
    (seen : Present K.left x z) : Estimate (K.glue P Q) x z g := by
  cases z with
  | none => exact ready.spread_left seen.1 h
  | some y => exact ready.separate_left seen.1 (seen.2 y rfl) h

theorem right [Fintype V] {K : Fork I V} (h : Estimate Q x z g) (ready : K.Ready P Q)
    (seen : Present K.right x z) : Estimate (K.glue P Q) x z g := by
  cases z with
  | none => exact ready.spread_right seen.1 h
  | some y => exact ready.separate_right seen.1 (seen.2 y rfl) h

theorem lift [Fintype V] {A : I → Law V} {s : Finset I} (h : Estimate P x z g)
    (comp : P.All fun B => (pool s A).Below (pool s B) R) :
    Estimate (P.map (replace R s A)) x z g := by
  cases z with
  | none => exact Spread.replace h comp
  | some y => exact Separate.replace h comp

variable {α : Type*} {F : Trial α} {m : V → ℝ} {S : F.Ω → Stage I V m}
  {A : I → Law V} {B : Set V} (ok : ∀ u, (S u).Interface R B A)

theorem mix (h : ∀ u, Estimate (S u).trial x z g) :
    Estimate (Stage.mix F S ok).trial x z g := by
  intro t
  dsimp only [Stage.mix]
  rw [Trial.bind_E]
  exact Trial.le _ fun u => h u t

/-- A successful coefficient gives gain `d` minus proxy loss `a`.
All samples, including failures, have nonnegative absolute value. -/
theorem success {p d a : ℝ} {E : α → Prop} (chance : p ≤ F.chance E)
    (hd : 0 ≤ d) (ha : 0 ≤ a)
    (h : ∀ u, E (F.val u) → Estimate (S u).trial x z (d-a)) :
    Estimate (Stage.mix F S ok).trial x z (p*d-a) := by
  intro t
  dsimp only [Stage.mix]
  rw [Trial.bind_E]
  apply F.chance_pay chance hd
  · intro u
    exact add_nonneg (Trial.le _ (fun _ => abs_nonneg _)) ha
  · intro u hit
    exact sub_le_iff_le_add.mp (h u hit t)

#print axioms Present.mono
#print axioms reading
#print axioms Estimate
#print axioms bind
#print axioms left
#print axioms right
#print axioms lift
#print axioms mix
#print axioms success

end Estimate
end GNRS.Width
