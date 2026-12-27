import Proofs.Combinatorics.GNRSWidthSolve

/-!
# Extracting one global cut law from the finished tree

Each recording implication passes to the root, and so does every
completed estimate. Take a deterministic initial field list and
average over the slots only after finishing all tree operations.
-/

noncomputable section
open scoped Classical
namespace GNRS.Width
open Assembly SimpleGraph Finset Relation

namespace Branch

variable {V : Type*} {G : SimpleGraph V} {n : ℕ} {D : Decomposition G n}
  {b c d j : Fin (n+1)} {s : Finset (Fin (n+1))}

variable [PseudoMetricSpace V] [Fintype V]
  {H : V → ℝ} {k m r : ℕ} {M β γ : ℝ}
  {C : Setup k m r M β γ} {T : Room H} {K : Type} {P Q : Plot K C T}
  {F : Fin (n+1) → Plot K C T}


variable {localData : Fin (n+1) → Plot K C T → Plot K C T → Prop}

variable {A : Fin (n+1) → Plot K C T} (ok : ∀ b, Done D localData F b (A b))
include ok

theorem ascend (h : D.Below c b) : (F c).Passes (F b) := by
  induction h with
  | refl => exact .refl _
  | @tail d e _ step ih =>
    have go := (ok e).raw.keep d (child_iff.mpr step)
    exact ih.trans (go.toPasses.trans (ok e).pass)

theorem certify {x y : V} (hx : x ∈ D.bag b) (hy : y ∈ D.bag b)
    (rise : γ * dist x y ≤ H y - H x) : (F 0).Cert x y := by
  apply (ascend ok (D.below_root b)).cert
  apply (ok b).pass.cert
  exact (ok b).raw.initial.cert (Plot.start_cert hx hy rise)

theorem complete (x : V) : x ∈ (F 0).region := by
  rw [(ok 0).fit.whole]
  obtain ⟨b,hb⟩ := D.cover x
  exact ⟨b,D.below_root _,hb⟩

#print axioms ascend
#print axioms certify
#print axioms complete

end Branch
end GNRS.Width

namespace GNRS.Width.Display
open SimpleGraph Problem Assembly Finset Branch

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {n k r : ℕ} {l : V → V → ℝ}
  {D : Decomposition G n} {a : ℝ} {h : V → ℝ} (P : Display D l h k a)
  {C : Setup k (perScale k a) r (coverBound k) (unit k a) (orderUnit k a)}


/-- The single law on the extended graph, including every gap test
whose averaged estimate has been obtained anywhere in the tree. -/
theorem extract {K : Type} :
    let _ := P.metric
    ∀ {T : Room P.H} {localData : Fin (n+1) → Plot K C T → Plot K C T → Prop}
      {F A : Fin (n+1) → Plot K C T},
      (∀ b, Done P.tree localData F b (A b)) →
      ∃ L : Law P.X, P.Compatible L ∧ ∀ b x y s,
        (F b).Earn x (some y) s → s / (C.slots:ℝ) ≤ L.cost x y := by
  intro inst T localData F A ok
  let Z := Deck.initial C T
  let f : K → C.Index := fun _ => ⟨0, C.positive⟩
  let U := (F 0).play Z f
  let _ : Nonempty C.Index := ⟨⟨0,C.positive⟩⟩
  refine ⟨U.trial.law, P.compatible (r := 4*T.size) ?_ ?_, ?_⟩
  · intro x
    apply U.mean
    change x ∈ ((F 0).play Z f).region
    rw [((F 0).ok Z f).region]
    exact complete ok x
  · intro i p q b hp hq rise
    exact U.rising p q (certify ok (b := b) hp hq rise Z f) i
  · intro b x y s earned
    have h := (ascend ok (P.tree.below_root b)).earn earned
    simpa only [Fintype.card_fin] using
      (Trial.law_lower (P := U.trial) (x := x) (y := y) (g := s) (h.2 Z f))

#print axioms extract

end GNRS.Width.Display
