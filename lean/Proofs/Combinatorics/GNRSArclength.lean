import Proofs.Combinatorics.GNRSWalkLoss
import Proofs.Combinatorics.GNRSWitnessTransfer

/-!
# Original arclength in the GNRS walk estimate

The scale induction of §6 of `Research/GNRSChangingLengths.md` uses abstract
walks. The witness transfer and the window estimates in §§4–5 use real
parameters instead. A parametrization identifies every closed subinterval
with a subwalk and gives the original arclength integral. The endpoint
distance bound then gives the speed bound, and `Local` gives (8) on the
parameter interval. These implications include walks of length zero.
-/

noncomputable section

namespace GNRS.Changing.Walks

open Set MeasureTheory GNRS.AffineEnergy

variable {X W : Type*} [MetricSpace X]

/-- The map `Q` traverses `p` in original arclength and stays at the
corresponding endpoint on each exterior ray. Only the full walk needs
an integral formula. Subintervals need their length and endpoints. -/
structure Parametrized (G : Walks X W) (p : W) (Q : ℝ → X) : Prop where
  left : ∀ t ≤ 0, Q t = G.src p
  right : ∀ t ≥ G.len p, Q t = G.dst p
  subinterval : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ G.len p →
    ∃ q, G.subwalk q p ∧ G.len q = y - x ∧ G.src q = Q x ∧ G.dst q = Q y
  ds : ∀ f : C(X, ℝ), G.ds p f = ∫ t in Icc 0 (G.len p), f (Q t)

namespace Parametrized

variable {G : Walks X W} {p : W} {Q : ℝ → X}

/-- Both distance estimates are symmetric in the parameters. Use the
subwalk in parameter order, even when the arguments arrive in reverse. -/
private lemma segment (hp : G.Parametrized p Q)
    (x : ℝ) (hx : x ∈ Icc 0 (G.len p)) (y : ℝ) (hy : y ∈ Icc 0 (G.len p)) :
    ∃ q, G.subwalk q p ∧ G.len q = dist x y ∧
      dist (G.src q) (G.dst q) = dist (Q x) (Q y) := by
  wlog hxy : x ≤ y generalizing x y
  · rw [dist_comm x y, dist_comm (Q x) (Q y)]
    exact this y hy x hx (le_of_not_ge hxy)
  obtain ⟨q, hq, hlen, hsrc, hdst⟩ := hp.subinterval x y hx.1 hxy hy.2
  refine ⟨q, hq, ?_, by rw [hsrc, hdst]⟩
  rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hxy), hlen]

/-- Project both real parameters onto the arclength interval. Projection
does not increase distance, and the exterior extensions preserve the two
images. On the interval apply the endpoint bound to the intervening walk. -/
theorem lip (hp : G.Parametrized p Q) : LipschitzWith 1 Q := by
  have hL : 0 ≤ G.len p := dist_nonneg.trans (G.endpoint p)
  have fixed (t : ℝ) : Q (projIcc 0 (G.len p) hL t) = Q t := by
    rcases le_total t 0 with ht | ht
    · rw [projIcc_of_le_left hL ht]
      exact (hp.left 0 le_rfl).trans (hp.left t ht).symm
    rcases le_total (G.len p) t with ht' | ht'
    · rw [projIcc_of_right_le hL ht']
      exact (hp.right _ le_rfl).trans (hp.right t ht').symm
    rw [projIcc_of_mem hL ⟨ht, ht'⟩]
  apply LipschitzWith.mk_one
  intro x y
  obtain ⟨q, _, hlen, hd⟩ := hp.segment _ (projIcc 0 _ hL x).property _
    (projIcc 0 _ hL y).property
  rw [fixed, fixed] at hd
  rw [← hd]
  refine (G.endpoint q).trans (hlen.le.trans ?_)
  simpa only [Subtype.dist_eq, NNReal.coe_one, one_mul] using
    (LipschitzWith.projIcc hL).dist_le_mul x y

/-- The geometric lower bound (8) on the interval where the walk runs.
It would generally fail across the constant exterior extensions. -/
theorem geo (hp : G.Parametrized p Q) {R : ℝ} (hloc : G.Local R p) :
    ∀ x ∈ Icc 0 (G.len p), ∀ y ∈ Icc 0 (G.len p), dist x y ≤ 64 * R →
      9 / 10 * dist x y ≤ dist (Q x) (Q y) := by
  intro x hx y hy hxy
  obtain ⟨q, hq, hlen, hd⟩ := hp.segment x hx y hy
  rw [← hlen, ← hd]
  exact hloc q hq (hlen.le.trans hxy)

/-- Restrict any real contraction to the walk for the chord estimates. -/
theorem height (hp : G.Parametrized p Q) {h : X → ℝ} (hh : LipschitzWith 1 h) :
    OnWalk (h ∘ Q) (G.len p) := by
  refine ⟨dist_nonneg.trans (G.endpoint p), ?_, ?_, ?_⟩
  · simpa only [one_mul] using hh.comp hp.lip
  · exact fun t ht => congrArg h ((hp.left t ht).trans (hp.left 0 le_rfl).symm)
  · exact fun t ht => congrArg h ((hp.right t ht).trans (hp.right _ le_rfl).symm)

/-- Distance from the root supplies the second contraction of §5. -/
theorem radial (hp : G.Parametrized p Q) (o : X) :
    OnWalk (fun z => dist o (Q z)) (G.len p) :=
  hp.height (LipschitzWith.dist_right o)

end Parametrized

/-- Apply the parametrization to an original shortest walk. Its terminal
time is exactly the distance used by the witness transfer in §4. -/
theorem hasSegments (G : Walks X W) (hparam : ∀ p, ∃ Q, G.Parametrized p Q) :
    WitnessTransfer.HasSegments X := by
  intro x y
  obtain ⟨p, hsrc, hdst, hlen⟩ := G.shortest x y
  obtain ⟨Q, hp⟩ := hparam p
  exact ⟨Q, (hp.left 0 le_rfl).trans hsrc, (hp.right _ hlen.le).trans hdst,
    hp.lip.lipschitzOnWith⟩

#print axioms Parametrized.segment
#print axioms Parametrized.lip
#print axioms Parametrized.geo
#print axioms Parametrized.height
#print axioms Parametrized.radial
#print axioms hasSegments

end GNRS.Changing.Walks
