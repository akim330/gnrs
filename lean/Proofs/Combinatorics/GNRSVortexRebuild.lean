module

public import Proofs.Combinatorics.GNRSVortexRemainder
public import Proofs.Combinatorics.GNRSVortexRepair
public import Proofs.Combinatorics.GNRSVortexPlacement

/-!
# Constructing the ordered vortex remaining after the cut

For `sub:cut` in `Papers/gnrs-article.tex`, slots of surviving
spokes specify the order. The unused slots need no indexed vertex,
so the bag repair works even when no terminals survive. The new
bag size is bounded by (m + 1)w for m deleted perimeter indices.
The geometric inputs here are one shared boundary component and
the obstruction to disjoint alternating connections on that component.
-/

@[expose] public section

noncomputable section
namespace GNRS.Vortex.Forest
open SimpleGraph Steiner Sum

variable {V P I : Type*} [Fintype V] [Finite P] [Finite I]
  {F G : SimpleGraph V} {Y T : Set V} {π : T → P} {l : V → V → ℝ}
  (A : Forest G F Y T l) {B : SimpleGraph (Y ⊕ P)} {J : Set (Sym2 (Y ⊕ P))}
  (D : FlagMap (auxiliary F Y T π) I) {flag : T → I} {w : ℕ} {o : I}

local notation "U" => A.keep π B J
local notation "R" => A.gamma π B J
local notation "Z" => A.cut (A.keep π B J)

/-- The new bags live on the remaining vertices themselves.
In particular there are no dummy host vertices to discard. -/
def rebuilt (C : Parts G F Y T π)
    (pole : ∀ t, D.tail (flag t) = inr (π t))
    (base : ∀ t, D.tail (D.a (flag t)) = inl (⟨t, A.inside t.property⟩ : Y))
    (bag : T → Set V) (small : ∀ t, (bag t).ncard ≤ w)
    (site : ∀ t, (t : V) ∈ bag t)
    (occurs : ∀ x, (x ∉ Y ∨ x ∈ T) → ((D.old flag).induce {t | x ∈ bag t}).Connected)
    (extra : ∀ x y, G.Adj x y → ¬ (internal F Y).Adj x y → ∃ t, x ∈ bag t ∧ y ∈ bag t)
    (ho : (A.poles π).graph ≤ B) (ht : B.IsTree)
    (hj : J ⊆ (auxiliary F Y T π).edgeSet \ B.edgeSet)
    (hub : ∀ i, D.tail i ∈ A.retained U → D.place R i = D.place R o)
    (clean : Clean ((internal F Y).induce Zᶜ) {x | x.val ∈ T} (D.postPos flag R o Z)) :
    Ordered (G.induce Zᶜ) (region Y T Z) ((internal F Y).induce Zᶜ)
      ((2 * (Nat.card P - 1 + J.ncard) + 1) * w) (D.span R o) where
  toBase := C.remainder Z
  bag := Repair.newBag bag (A.tips U) (fun t => D.slot R o (flag t)) Z
  pos := D.postPos flag R o Z
  small := by
    intro i
    have hs : (A.tips U).card ≤ 2 * (Nat.card P - 1 + J.ncard) := by
      rw [A.tips_count]
      exact A.cut_count π B J ho ht
    exact (Repair.small bag (A.tips U) (fun t => D.slot R o (flag t)) Z small
      (A.slot_inj D pole base ho hj hub) i).trans
        (Nat.mul_le_mul_right w (Nat.succ_le_succ hs))
  occurs := by
    intro x hx
    exact Repair.occurs bag (A.tips U) (fun t => D.slot R o (flag t)) Z
      (A.carry D pole base ho hj hub) (occurs x hx)
  extra := by
    intro x y e he
    obtain ⟨t, hx, hy⟩ := extra x y e he
    exact ⟨D.slot R o (flag t), ⟨t, hx, .inr rfl⟩, ⟨t, hy, .inr rfl⟩⟩
  site := by
    intro x hx y e
    have hm := incident hx e
    rw [D.postPos_eq _ _ _ _ x hm]
    exact ⟨⟨x, hm⟩, site _, .inr rfl⟩
  clean := remaining_clean clean

end GNRS.Vortex.Forest
