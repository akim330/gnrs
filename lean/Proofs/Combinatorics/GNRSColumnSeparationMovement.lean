import Proofs.Combinatorics.GNRSColumnSeparationActive
import Proofs.Combinatorics.GNRSColumnChartMainBatch

/-!
# Movement in the actual winning branch of a batch

The update is first computed in the old raw orientation. An available
offer bounds the winning value even in the presence of ties. If no
offer is available the signal is unchanged. We apply these statements
to the actual collection of kept main cells, in either endpoint order.
-/

noncomputable section
open scoped Classical
set_option maxRecDepth 4000
namespace GNRS.Column.Root.Contour.Region
open SimpleGraph Problem Separation

variable {V N L : Type*} [Fintype V] {G : SimpleGraph V} {l : V → V → ℝ} {o : V}
  {R : Root G l o} {D : R.Contour} {F : R.Duo} {r low κ : ℝ} {x : V}
  {I : Set ℝ} {S : D.Region I} {n m : ℕ}

namespace Round
variable [Fintype L] {P : Plane (R.Index × ℝ)} {flag : Bool} {A : D.Valid κ r flag P}
  (C : Round A S L)

/-- The threshold gap is exactly the raw gain times the chart scale. -/
lemma displacement (hk : 0 < κ) (z : R.Index × ℝ) :
    |C.award.signal P κ z - P.field z| = κ*((C.result z).1 - A.old C.σ z) := by
  rw [C.signal,C.old,physical,physical,withSign_sub,← mul_sub,abs_mul,abs_of_pos hk,
    abs_of_nonneg (sub_nonneg.mpr (C.base z))]

/-- The physical movement is at least that of any individual offer
at a point at which this offer is active. -/
theorem lower (hk : 0 < κ) (b : L) (w : S.Point) (here : S.Here w.col) (dom : C.domain b w) :
    κ*((C.input b w).1 - A.old C.σ (point w)) ≤
      |C.award.signal P κ (point w) - P.field (point w)| := by
  rw [C.displacement hk]
  exact mul_le_mul_of_nonneg_left (sub_le_sub
    (show (C.input b w).1 ≤ (C.result (point w)).1 from (C.maximum w here).top b dom) le_rfl) hk.le

/-- No active domain means the old branch is the only candidate. -/
lemma untouched (z : R.Index × ℝ)
    (off : ∀ b (h : z.2 ∈ I), S.Here z.1 → ¬ C.domain b ⟨z.1,z.2,h⟩) :
    C.award.signal P κ z = P.field z := by
  rcases C.wins z with h | ⟨b,h,here,dom,_⟩
  · rw [C.signal,C.old,h]
  exact (off b h here dom).elim

end Round

variable (A : D.Valid (1/10^70) r false (F 0)) (hr : 0 < r)
  (band : I = Set.Icc low (low+r/10^64)) (wide : S.Wide) (width : S.a = r/10^64)
  (j : Fin (n+1)) (c : Set R.Index → Bool) (hm : 0 < m)
  (slots : ∀ b : S.Active F r j c, Slots (b.clip hr wide width A).A N Unit m)
  (a : Noises N m)

/-- The endpoint whose coin is off sees no proposals at all. -/
theorem main_untouched (off : c (S.mainKey r j (.inl x)) = false) :
    ((mainBatch A hr band wide width j c hm slots).award (by norm_num) a).signal
        (F 0) (1/10^70) (Links.Schedule.point R x) = (F 0).field (Links.Schedule.point R x) := by
  apply Round.untouched
  intro b _ _
  exact suppressed hr off b

/-- If a designated endpoint does not descend, switching on its own
coin suffices independently of all other coins and of the table. -/
theorem main_moved
    (hx : (Links.Schedule.point R x).2 ∈ I) (here : S.Here (.inl x))
    (same : D.links.Together F x (5*r))
    (pad : S.padded (Tiling.low (r/1000) j (S.b (.inl x))) (r/1000) (r/1000/50) (.inl x))
    (flat : Plateau r (1/10^70) low (Links.Schedule.point R x).2)
    (no : ¬ Descends r ((oldAt A x).raw ∘ point) (vertex S x hx))
    (on : c (S.mainKey r j (.inl x)) = true) :
    2*(1/10^160)*r ≤
      |((mainBatch A hr band wide width j c hm slots).award (by norm_num) a).signal
        (F 0) (1/10^70) (Links.Schedule.point R x) - (F 0).field (Links.Schedule.point R x)| := by
  let M := mainBatch A hr band wide width j c hm slots
  have hk : 0 < (1:ℝ)/10^70 := by norm_num
  obtain ⟨b,mem⟩ := covered hr hx here same on
  let w := vertex S x hx
  have dom : w.col ∈ (M.clip b).C := mem
  have shape : (M.clip b).C = S.mainKey r j w.col := b.2.1.identify hr mem
  have fail : ¬ Descends r (M.clip b).s w := by
    change ¬ Descends r (b.clip hr wide width A).s w
    rw [b.clip_at hr wide M.closed width A hx mem]
    exact no
  have gain := (M.clip b).raises M.hm (M.draw b) (κ := 1/10^70) (x := w)
    wide M.closed hr hk (by linarith only [width,hr]) here shape pad flat fail a
  rw [M.agrees b w dom] at gain
  refine le_trans ?_ ((M.round hk a).lower hk b w here dom)
  change _ ≤ (1/10^70)*(((M.clip b).offer M.hm (M.draw b) (1/10^70) low a w).1 -
    A.old true (w.col,w.ht))
  linarith only [gain,hr]

#print axioms Round.displacement
#print axioms Round.lower
#print axioms Round.untouched
#print axioms main_untouched
#print axioms main_moved

end GNRS.Column.Root.Contour.Region
