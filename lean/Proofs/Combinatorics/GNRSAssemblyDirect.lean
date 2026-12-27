import Proofs.Combinatorics.GNRSAssemblyBands

/-!
# From the core estimate to the direct law in all bags

The core law is needed only on pairs of length at most α/576 times
the distance of one endpoint to the anchors. The two temporary laws
handle every other direct test. As in §7, all constants are fixed
before the number and sizes of the bags.
-/

noncomputable section
namespace GNRS.Assembly
open SimpleGraph Problem Runs Metric Slots

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {l : V → V → ℝ}
  {h : V → ℝ} {k n B : ℕ} {α π γ : ℝ}

/-- The local estimate from the cell construction. The anchor sets
may be chosen at the same time as the law, independently in each bag.
In the paper they are the inputs together with the exceptional vertices,
adding a root point if necessary. -/
def Decomposition.LocalCore (T : Decomposition G n) (gc : G.Connected)
    (hl : Lengths G l) (B : ℕ) (α γ : ℝ) (L : Law V) : Prop :=
  let _ := hl.metric gc
  ∃ Q : Fin (n+1) → Set V, (∀ b, T.input b ⊆ Q b) ∧
    (∀ b, (Q b).Nonempty) ∧ (∀ b, (Q b).ncard ≤ B) ∧
    ∀ b, ∀ x ∈ T.bag b, ∀ y ∈ T.bag b, 0 < dist x y →
      dist x y ≤ α/576 * infDist y (Q b) → γ * dist x y ≤ L.cost x y

/-- Combine the local factor with the two uniform temporary gains. -/
def directFactor (k B : ℕ) (α π γ : ℝ) :=
  min γ (min (anchorFactor k B) (bandFactor k α π (α/576))) / 3

lemma directFactor_pos (k B : ℕ) (ha : 0 < α) (hp : 0 < π) (hg : 0 < γ) :
    0 < directFactor k B α π γ :=
  div_pos (lt_min hg (lt_min (anchorFactor_pos k B)
    (bandFactor_pos k ha hp (by positivity)))) (by norm_num)

omit [Fintype V] in
/-- Mix three laws with equal weights. The winning law may differ
from one ordered pair to another. -/
private lemma thirds {d : V → V → ℝ} {C N A : Law V}
    (hc : Fits d h C) (hn : Fits d h N) (ha : Fits d h A) :
    ∃ L : Law V, Fits d h L ∧ ∀ x y, ∀ t : ℝ,
      t ≤ C.cost x y ∨ t ≤ N.cost x y ∨ t ≤ A.cost x y → t/3 ≤ L.cost x y := by
  let laws (j : Fin 3) := if j = 0 then C else if j = 1 then N else A
  have ok (j) : Fits d h (laws j) := by unfold laws; split; exact hc; split; exact hn; exact ha
  obtain ⟨L,fit,each⟩ := pool laws ok
  refine ⟨L,fit,?_⟩
  intro x y t win
  have step (j) (hj : t ≤ (laws j).cost x y) : t/3 ≤ L.cost x y := by
    have e := each j x y
    rw [Fintype.card_fin,Nat.cast_ofNat] at e
    exact (div_le_div_of_nonneg_right hj (by norm_num : (0:ℝ) ≤ 3)).trans e
  rcases win with h | h | h
  · exact step 0 h
  · exact step 1 h
  · exact step 2 h

/-- The direct estimate now needs only the local core law as input.
Both temporary constructions use the actual padding on the host. -/
theorem Decomposition.direct_of_local (T : Decomposition G n) (P : Pieces T k)
    (gc : G.Connected) (hl : Lengths G l) (hh : ∀ x y, |h x - h y| ≤ distance G l x y)
    (pad : Padding (distance G l) α π) (ha : 0 < α) (ha' : α ≤ 1/8)
    {C : Law V} (hc : Fits (distance G l) h C) (core : T.LocalCore gc hl B α γ C) :
    ∃ L : Law V, Fits (distance G l) h L ∧
      T.Direct (distance G l) L.cost (directFactor k B α π γ) := by
  let _ := hl.metric gc
  obtain ⟨Q,sub,ne,bound,localPair⟩ := core
  obtain ⟨N,hn,near⟩ := anchors T P gc hl hh Q sub bound
  obtain ⟨A,haA,mid⟩ := bands T P gc hl hh Q sub pad ha (by linarith only [ha'])
    (by positivity : 0 < α/576) (by linarith only [ha'])
  obtain ⟨L,fit,each⟩ := thirds hc hn haA
  refine ⟨L,fit,?_⟩
  intro b x hx y hy hd away
  have ordered (p) (pm : p ∈ T.bag b) (q) (qm : q ∈ T.bag b)
      (pos : 0 < dist p q) (out : Away dist (T.input b) p (dist p q / 16)) :
      directFactor k B α π γ * dist p q ≤ L.cost p q := by
    rw [directFactor,div_mul_eq_mul_div]
    apply each
    by_cases small : dist p q ≤ α/576 * infDist q (Q b)
    · exact Or.inl ((mul_le_mul_of_nonneg_right (min_le_left ..) pos.le).trans
        (localPair b p pm q qm pos small))
    right
    by_cases test : (∃ z ∈ Q b, dist q z ≤ dist p q / 64) ∨
        dist p q / 1024 ≤ |infDist p (Q b) - infDist q (Q b)|
    · exact Or.inl ((mul_le_mul_of_nonneg_right
        (le_trans (min_le_right ..) (min_le_left ..)) pos.le).trans (near b p pm q qm out test))
    obtain ⟨noPoint,close⟩ := not_or.mp test
    have low : dist p q / 64 ≤ infDist q (Q b) := by
      apply (le_infDist (ne b)).mpr
      exact fun z hz => le_of_not_gt fun lt => noPoint ⟨z,hz,lt.le⟩
    exact Or.inr ((mul_le_mul_of_nonneg_right
      (le_trans (min_le_right ..) (min_le_right ..)) pos.le).trans
        (mid b p pm q qm pos low (lt_of_not_ge small) (le_of_not_ge close)))
  rcases away with ax | ay
  · exact ordered x hx y hy hd ax
  · rw [hl.dist_symm gc x y,L.symm x y]
    rw [hl.dist_symm gc x y] at hd ay
    exact ordered y hy x hx hd ay

#print axioms Decomposition.LocalCore
#print axioms directFactor_pos
#print axioms Decomposition.direct_of_local
end GNRS.Assembly
