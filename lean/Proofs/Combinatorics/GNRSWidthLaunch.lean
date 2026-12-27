import Proofs.Combinatorics.GNRSWidthUpdate

/-!
# A complete station transition

The negative member of each distance pair supplies the charging
threshold. Exact conservation in the selected block and unchanged
fields outside it suffice for the whole upward lift.
-/

noncomputable section
open scoped Classical
namespace GNRS.Width
open Assembly Finset Relation

variable {V : Type*} [PseudoMetricSpace V] {A B : Set V} {π : V → V}
  {H R : V → ℝ} {k m r : ℕ} {M β γ : ℝ} {C : Setup k m r M β γ}
variable {T : Room H} {Z : Deck C T} {S : Station dist H R A B π k m M β}


namespace Plan
variable [Fintype V] (P : Plan Z S) {g : V → ℝ}

theorem negative (hg : Free dist B g) (v : V) :
    ∃ i ∈ P.slots, v ∈ A →
      Threshold ((P.commit hg).law i) B (tilt π dist P.base C.a v) := by
  by_cases hv : v ∈ A
  · obtain ⟨j,hj⟩ := P.tilts.covers v hv
    refine ⟨P.order (.inr j.succ), (P.order (.inr j.succ)).property, fun _ =>
      Threshold.of_sweep ((P.commit hg).sweep _) ?_⟩
    intro x hx
    change H x + P.change g (P.order (.inr j.succ)) x = _
    rw [P.changed]
    simp only [Sum.elim_inr, Pi.add_apply, Pi.neg_apply, shift, Fin.cases_succ, hj x hx,
      tilt, base]
    ring
  · exact ⟨P.plus, P.plus_mem, fun hit => (hv hit).elim⟩

theorem mass (hg : Free dist B g) :
    (pool P.slots Z.law).mass = (pool P.slots (P.commit hg).law).mass := by
  rw [pool_mass, pool_mass]
  exact sum_congr rfl fun i _ => (Z.sweep i).mass.trans ((P.commit hg).sweep i).mass.symm

theorem one (hg : Free dist B g) (x : V) :
    (pool P.slots Z.law).oneMass x = (pool P.slots (P.commit hg).law).oneMass x := by
  rw [pool_oneMass, pool_oneMass]
  simp only [(Z.sweep _).oneMass, ((P.commit hg).sweep _).oneMass, Deck.level, sum_add_distrib,
    P.sum]
  exact congrArg (fun u => _ + (_ + u)) (P.cancellation g x).symm

theorem compare (hg : Free dist B g) :
    (pool P.slots Z.law).Below (pool P.slots (P.commit hg).law) B := by
  choose σ mem neg using P.negative hg
  exact station_comparison S (zero_lt_one.trans_le C.resolve.cover)
    C.resolve.pos.le C.resolve.unit C.resolve.tol C.amp C.tiny dist_self
    (fun _ _ => dist_nonneg) C.ratio (by rw [P.card]; exact C.budget) P.field
    (fun i _ => Z.level_field _ i) P.narrow
    (fun i _ => Threshold.of_sweep (Z.sweep i) (fun _ _ => rfl))
    (fun v hv => ⟨mem v, neg v hv⟩) (P.mass hg) (fun x _ => P.one hg x)

/-- Apply the station inequality to every prepared child assignment,
whatever refreshes have already been made beneath this station. -/
theorem canLift (hg : Free dist B g) {Y : Stage C.Index V (Deck.target C T)}
    (face : Y.face = B) (ref : Y.ref = (P.commit hg).law) :
    Y.CanLift P.slots Z.law := by
  constructor
  · rw [face, ref]
    exact P.compare hg
  · intro i hi
    rw [ref]
    exact (P.commit hg).agrees (P.frozen hg hi) _
  · intro i _
    exact sweep_chain (Z.sweep i) _

#print axioms negative
#print axioms mass
#print axioms one
#print axioms compare
#print axioms canLift

end Plan
end GNRS.Width
