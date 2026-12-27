module

public import Proofs.Combinatorics.GNRSAssemblyScheduleRates
public import Proofs.Combinatorics.GNRSAssemblyRefreshSampler
public import Proofs.Combinatorics.GNRSAssemblyDisintegrate

/-!
# One averaged separator law with a fresh block for every test

The random choices for §8 are made in three stages. First choose the
partitions. Then draw independent grid blocks, one for the singleton
root and each incoming adhesion. Finally apply the threshold sampler
to the resulting prepared tree. The disintegration theorem permits
testing any one of the launches in this *same* averaged law.
-/

@[expose] public section

noncomputable section
namespace GNRS.Assembly.Schedule
open SimpleGraph Problem Slots Metric Finset

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {n k : ℕ} {T : Decomposition G n}
  {l : V → V → ℝ} {h : V → ℝ} {o : V} {α π : ℝ}
  {Ω : Type} [Fintype Ω]

namespace Parameters

/-- A sample certificate for every comparison with a large enough
conditional slope. `a` is the launch to test, `t` the station whose
breakpoints are read, `u` the station containing the comparison point
`z`. The affine calculation is allowed to use a different point `p`.
For the two tests we will take respectively `p = z` and `p = x`. -/
def Testable (B : Parameters (max 1 k) α π) (D : Plan T B.m h o)
    (P : Pieces T k) (gc : G.Connected) (hl : Lengths G l) (ho : o ∈ T.bag 0)
    (J : Finset ℤ) (w : Ω → ℝ) (label : Ω → ℤ → V → V) (E : Law V) (Δ : ℝ) : Prop :=
  let _ := hl.metric gc
  ∀ i j, ∀ x, ∀ hx : x ∈ T.bag i, ∀ y ∈ T.bag j,
    let C := T.chain i
    let A := C.route P gc hl hx ho
    ∀ s a t u : ℕ, 0 < s → s ≤ t → a ≤ t → t ≤ C.depth →
    t ≤ u → u ≤ C.depth + 1 → u ≤ A.retire B.K a → ¬ T.Below j (C.node s) →
    ∀ z ∈ A.P u, ∀ (p : V) (r ρ : ℝ) (good : Finset Ω),
      r ≤ Δ → ρ ≤ ∑ e ∈ good, w e →
      (∀ e ∈ good, ∀ g : Fin (n+1) → Block V J (max 1 k), ∀ q ∈ A.P t,
        Steep (max 1 k) r (fun v =>
          let f := perturb T o (label e) B.η B.L (Function.update g (C.node a) v)
          D.level f (C.node a) p - D.level f (C.node a) q)) →
      Samples E (max 1 k) B.m (A.P t) y p z r ρ

/-- Supply the sampler to every deterministic preparation, then average
the full laws. The equality of arrivals is used for every route, both
when the tested launch precedes the separator and when it follows it. -/
theorem sample (B : Parameters (max 1 k) α π) (D : Plan T B.m h o)
    (P : Pieces T k) (gc : G.Connected) (hl : Lengths G l) (ho : o ∈ T.bag 0)
    (hh : ∀ x y, |h x - h y| ≤ distance G l x y)
    (agree : let _ := hl.metric gc
             ∀ i, ∀ x, ∀ hx : x ∈ T.bag i, ∀ t ≤ (T.chain i).depth,
               D.old ((T.chain i).node t) = ((T.chain i).route P gc hl hx ho).old B.K t)
    (J : Finset ℤ) (w : Ω → ℝ) (pos : ∀ e, 0 ≤ w e) (one : ∑ e, w e = 1)
    (label : Ω → ℤ → V → V) :
    ∃ (E : Law V) (Δ : ℝ), Fits (distance G l) h E ∧
      (∀ x y, distance G l x y ≤ Δ) ∧ B.Testable D P gc hl ho J w label E Δ := by
  let _ := hl.metric gc
  obtain ⟨M,Δ,hm,_,diam,ready⟩ := D.cutoff (J := J) P B.eta_pos.le B.list_pos B.scale
  let f (e : Ω) (g : Fin (n+1) → Block V J (max 1 k)) :=
    perturb T o (label e) B.η B.L g
  -- The station update, signed trace identities, threshold grid and
  -- tree sampler use the actual realized state, for every draw.
  choose L fits carry using fun e g =>
    (ready (label e) g).prepared.sampler gc hl B.count hm hh
  obtain ⟨E,fit,expose⟩ := disintegrate B.hk w pos one L fits
  refine ⟨E,Δ,fit,diam,?_⟩
  intro i j x hx y hy C A s a t u sep st atime td tu un ur outside z hz
    p r ρ good small mass slopes
  let b := C.node a
  apply expose B.m b (A.P t) y p z r ρ M good (fun e g => D.level (f e g) b) mass slopes
  · exact fun e g => (ready (label e) g).ends b p small
  · exact fun e g => (ready (label e) g).move hh b p z
  · intro e g
    exact D.refresh (f e g) (carry e g) P gc hl hx ho hy sep st atime td tu un outside
      (agree i x hx) ur hz
end Parameters
end GNRS.Assembly.Schedule
