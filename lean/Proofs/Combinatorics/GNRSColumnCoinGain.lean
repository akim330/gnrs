import Proofs.Combinatorics.GNRSColumnMode

/-!
# Payment from a finite prescription

After exposing the offsets, a single choice of mode and orientation
has probability one eighth. Up to 3,200,000,008 shared cell coins may
then be prescribed. The conditional chance of payment on the prescribed
event is one because every table is successful, even in the presence
of interpolation ties.
-/

noncomputable section
open scoped Classical
set_option maxRecDepth 4000
namespace GNRS.Column.Root.Contour.Stage
open SimpleGraph Problem Separation Links.Schedule

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {l : V → V → ℝ} {o : V}
  {R : Root G l o} {D : R.Contour} {F : R.Duo} {r s M : ℝ} {x y : V}
  {n : ℕ} (Z : D.Stage F r s M n) (h j : Noises Bool n)

/-- This bound is independent of the graph, frame and scale. -/
def chance : ℝ := ((2:ℝ)^3200000008)⁻¹ * (1/8)

/-- Keep the exponent symbolic to avoid evaluating a very large power. -/
lemma chance_pos : 0 < chance := by
  rw [chance]
  generalize (3200000008 : ℕ) = k
  positivity

/-- Pay for one mode and sign and for only the prescribed shared coins.
No extra probability is spent on the local interpolation tables. -/
theorem fixed_gain
    (prescribed : ∃ (m : Fin 4 × Bool) (S : Finset (Set R.Index)) (v : Set R.Index → Bool),
      S.card ≤ 3200000008 ∧ ∀ c, (∀ i ∈ S, c i = v i) →
        (Z.mode h j m c).Every (fun a => D.links.Pays r (1/10^160) F a.P x y)) :
    chance ≤ (Z.fixed h j).prob (fun a => D.links.Pays r (1/10^160) F a.P x y) := by
  obtain ⟨m,S,v,count,works⟩ := prescribed
  let event := fun b => b = m
  let test := fun c : Set R.Index → Bool => ∀ i ∈ S, c i = v i
  have paid : chance = ((2:ℝ)^3200000008)⁻¹ * modes.prob event := by
    rw [chance,show modes.prob event = 1/8 from mode_mass m]
  rw [paid]
  apply Draw.prob_bind_ge _ _ _ event
  intro b hb
  change b = m at hb
  subst b
  have coins : ((2:ℝ)^3200000008)⁻¹ ≤ 1 * (Draw.coins (Set R.Index)).prob test :=
    by rw [one_mul]; exact Draw.coin_event (Set R.Index) S v count
  refine coins.trans (Draw.prob_bind_ge _ _ _ test ?_)
  intro c hc
  exact (Draw.prob_out (Z.mode h j m c)
    (E := fun a => D.links.Pays r (1/10^160) F a.P x y) (works c hc)).ge

/-- A pair already paid by the old coordinates needs no cell coins.
The idle mode realizes exactly those old coordinates in both systems. -/
theorem fixed_stay (old : D.links.Pays r (1/10^160) F (idle F) x y) :
    chance ≤ (Z.fixed h j).prob (fun a => D.links.Pays r (1/10^160) F a.P x y) := by
  apply Z.fixed_gain h j
  refine ⟨(0,false),∅,fun _ => false,by simp,?_⟩
  intro c _
  simp only [mode,↓reduceIte]
  exact fun _ => old

#print axioms chance
#print axioms chance_pos
#print axioms fixed_gain
#print axioms fixed_stay

end GNRS.Column.Root.Contour.Stage
