import Proofs.Combinatorics.GNRSWidthSingle

/-!
# Testing both columns at launch

Before the first refresh, the marked columns of a reserved
common-bag slot have the exact original integrals. The law on
all columns may have changed. Transferring the gap therefore
uses only the two integrals and the prescribed station trace.
-/

noncomputable section
open scoped Classical
namespace GNRS.Width
open Assembly Finset

variable {V : Type*} {L N : Law V} {B : Set V} {x y : V} {s : ℝ}

theorem Gap.transfer (h : Gap L (insert y B) x s) (trace : N.AgreeOn L B)
    (hx : N.oneMass x = L.oneMass x) (hy : N.oneMass y = L.oneMass y) :
    Gap N (insert y B) x s := by
  refine ⟨by rw [hx]; exact h.low, by rw [hx,trace.mass]; exact h.high, ?_⟩
  rintro v (rfl | hv)
  · rw [hx, hy]
    exact h.apart _ (Set.mem_insert _ _)
  · rw [hx, trace.oneMass hv]
    exact h.apart _ (Set.mem_insert_of_mem _ hv)

#print axioms Gap.transfer

end GNRS.Width
end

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

variable {p : ℝ}

theorem pair_slot (h : P.Fixed i x) :
    x ∈ (O.result Z f u).mark (O.select Z f).plus ∧
      (O.result Z f u).trial.All fun D =>
        (D (O.select Z f).plus).oneMass x =
          ((O.child Z f u).law (O.select Z f).plus).oneMass x := by
  have hx := h (O.child Z f u) (O.names Z f)
  rw [O.here] at hx
  exact hx

theorem pair_gap (hx : P.Fixed i x) (hy : P.Fixed i y) (small : s ≤ T.size)
    (hit : PairTest (O.select Z f).base C.a P.face x y s (F.val u)) :
    (O.result Z f u).trial.All fun D =>
      Gap (D (O.select Z f).plus) (insert y (O.result Z f u).face) x s := by
  have sw := (O.child Z f u).sweep (O.select Z f).plus
  have tested : Clears ((O.child Z f u).level (O.select Z f).plus) P.face
      ((O.child Z f u).level (O.select Z f).plus y)
      ((O.child Z f u).level (O.select Z f).plus x) s := by
    rw [← O.here Z f, O.level]
    exact hit
  have gap := tested.gap sw
    (by linarith only [small,T.pos,(O.child Z f u).level_bound (O.select Z f).plus x])
  have ok := P.ok (O.child Z f u) (O.names Z f)
  have gap' : Gap ((O.child Z f u).law (O.select Z f).plus)
      (insert y (O.result Z f u).face) x s :=
    ok.face.symm ▸ gap
  intro v
  have trace := (O.result Z f u).trace v (O.select Z f).plus
  rw [show (O.result Z f u).ref = _ from ok.ref] at trace
  exact gap'.transfer trace ((O.pair_slot Z f u hx).2 v) ((O.pair_slot Z f u hy).2 v)

theorem pair_at (hx : P.Fixed i x) (hy : P.Fixed i y) (pos : 0 < s) (small : s ≤ T.size)
    (hit : PairTest (O.select Z f).base C.a P.face x y s (F.val u)) :
    Estimate (O.lifted Z f u).trial x (some y) s := by
  apply Estimate.lift _ (O.legal Z f u).compare_all
  apply two_frozen _ (O.pair_gap Z f u hx hy small hit) pos
  intro v
  apply ((O.result Z f u).chain v (O.select Z f).plus).mono
  exact Set.insert_subset (O.pair_slot Z f u hx).1
    (Set.insert_subset (O.pair_slot Z f u hy).1 ((O.result Z f u).inner _))

theorem pair (hx : P.Fixed i x) (hy : P.Fixed i y)
    (pos : 0 < s) (small : s ≤ T.size)
    (test : ∀ h0, Prepared dist H h0 C.a → p ≤ F.chance (PairTest h0 C.a P.face x y s)) :
    O.launch.Earn x (some y) (p * s) := by
  refine ⟨⟨hx.mem, fun _ e => Option.some.inj e ▸ hy.mem⟩, fun Z f => ?_⟩
  rw [← sub_zero (p*s)]
  refine Estimate.success (O.restored Z f)
    (test _ (O.select Z f).prepared) pos.le le_rfl ?_
  intro u hit
  rw [sub_zero]
  exact O.pair_at Z f u hx hy pos small hit

#print axioms pair_slot
#print axioms pair_gap
#print axioms pair_at
#print axioms pair

end Offer
end Plot
end GNRS.Width
