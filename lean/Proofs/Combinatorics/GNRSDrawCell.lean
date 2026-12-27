module

public import Proofs.Combinatorics.GNRSDraw
public import Proofs.Combinatorics.GNRSMarkedCell

/-!
# The random function of a single cell

Extend the weighted bits in (20) of `Research/GNRSChangingLengths.md`
by zero outside the chosen cell. The empty cell is allowed. Any local
requirements refer to vertices inside the cell, so in this case there
are no lower bounds to satisfy.
-/

@[expose] public section

noncomputable section
namespace GNRS.Draw
open SimpleGraph Problem Trace Assembly

variable {V ι : Type*} {G : SimpleGraph V}

/-- The pointwise and expected bounds before centering. -/
structure Cell (G : SimpleGraph V) (h : V → ℝ) (len m : V → V → ℝ)
    (T : Set V) (w : V → ℝ) (I : Finset ι) (x y : ι → V) (c β : ℝ) (P : Draw V) : Prop where
  off : ∀ v ∉ T, ∀ r, P.f r v = 0
  range : ∀ v ∈ T, ∀ r, 0 ≤ P.f r v ∧ P.f r v ≤ w v
  step : ∀ v ∈ T, ∀ z ∈ T, G.Adj v z → h v < h z →
    ∀ r, P.f r v - P.f r z ≤ distance G m v z
  upper : ∀ v ∈ T, ∀ z ∈ T, P.variation v z ≤ 2 * distance G m v z
  lower : ∀ i ∈ I,
    β * (Real.exp (-2) / 2 * c) * distance G len (x i) (y i) ≤ P.variation (x i) (y i)

/-- Construct the process inside a cell from a local cut law. -/
theorem single_cell {h : V → ℝ} {len m : V → V → ℝ} {T : Set V}
    {w : V → ℝ} {I : Finset ι} {x y : ι → V} {c β E : ℝ} (hβ : 0 ≤ β)
    (pos : 0 < E) (diam : ∀ v ∈ T, ∀ z ∈ T, distance G m v z ≤ E)
    (nonneg : ∀ v, 0 ≤ w v) (lip : ∀ v z, |w v - w z| ≤ distance G m v z)
    (cap : ∀ v ∈ T, w v ≤ E) (laws : ∃ L : Law V, LocalLaw G T h len m I x y c L)
    (ends : ∀ i ∈ I, x i ∈ T ∧ y i ∈ T ∧ β * E ≤ w (x i) ∧ β * E ≤ w (y i)) :
    ∃ P : Draw V, Cell G h len m T w I x y c β P := by
  classical
  rcases T.eq_empty_or_nonempty with rfl | ht
  · refine ⟨fixed (fun _ => 0), fun _ _ _ => rfl, ?_, ?_, ?_, ?_⟩
    · simp
    · simp
    · simp
    · intro i hi
      exact False.elim ((ends i hi).1)
  obtain ⟨L, hl⟩ := laws
  obtain ⟨M, hm, hs, hu, hd⟩ := hl.weighted pos ht diam
    (fun i hi => ⟨(ends i hi).1, (ends i hi).2.1⟩) w
    (fun v hv => ⟨nonneg v, cap v hv⟩) (fun v _ z _ => lip v z)
  let P : Draw V := {
    Ω := M.Ω
    finite := M.finite
    w := M.w
    pos := M.pos
    total := hm
    f := fun r v => if v ∈ T then M.weighted w r v else 0 }
  have hv : ∀ v ∈ T, ∀ z ∈ T, P.variation v z = M.variation w v z := by
    intro v hv z hz
    rw [variation_eq]
    apply Finset.sum_congr rfl
    intro r _
    change M.w r * |(if v ∈ T then M.weighted w r v else 0) -
      (if z ∈ T then M.weighted w r z else 0)| = _
    rw [ite_eq_left hv, ite_eq_left hz]
  refine ⟨P, ?_, ?_, ?_, ?_, ?_⟩
  · intro v h r
    exact ite_eq_right h
  · intro v h r
    have f : P.f r v = M.weighted w r v := ite_eq_left h
    rw [f]
    exact M.weighted_range w r (nonneg _) le_rfl
  · intro v h z k e up r
    have f : P.f r v = M.weighted w r v := ite_eq_left h
    have g : P.f r z = M.weighted w r z := ite_eq_left k
    rw [f, g]
    exact hs v h z k e up r
  · intro v h z k
    rw [hv v h z k]
    exact hu v h z k
  · intro i hi
    obtain ⟨hx, hy, bx, by'⟩ := ends i hi
    rw [hv _ hx _ hy]
    exact hd i hi β hβ bx by'

end GNRS.Draw
