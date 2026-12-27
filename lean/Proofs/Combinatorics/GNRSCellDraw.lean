import Proofs.Combinatorics.GNRSCellRefine
import Proofs.Combinatorics.GNRSDrawCells
import Proofs.Combinatorics.GNRSDrawMixture

/-!
# A centered perturbation from one family of local laws

The graph carries original lengths `l` and a shorter metric from `m`.
First form the cells of §9 of `Research/GNRSChangingLengths.md` and
sample a law in each of them. Average over the finite list of further
partitions and both parities together. This keeps the edge bounds in
every outcome and gives an absolute increment bound from below, even
after an arbitrary fixed translation of the increment.
-/

noncomputable section
open scoped Classical
namespace GNRS.Cells
open Chop SimpleGraph Trace Problem Assembly Finset

variable {V ι Λ : Type*} [Fintype V] [Fintype Λ] {G : SimpleGraph V}
  {k : ℕ} {h : V → ℝ} {m l : V → V → ℝ}
  {I : Finset ι} {x y : ι → V} {c : ℝ}

/-- The local hypothesis is used only on subsets of an old part with
small diameter. The size of each further cell can be much smaller. -/
def Local (G : SimpleGraph V) (h : V → ℝ) (l m : V → V → ℝ)
    (P : Family V Λ) (I : Finset ι) (x y : ι → V) (c : ℝ) : Prop :=
  ∀ a (T : Set V), T ⊆ P.cell a →
    (∀ v ∈ T, ∀ w ∈ T, distance G m v w ≤ P.size a) →
    ∀ J ⊆ I, (∀ i ∈ J, x i ∈ T ∧ y i ∈ T) →
      ∃ L : Law V, LocalLaw G T h l m J x y c L

/-- Loss for the marking step, the cell weights, centering and the
cost of a single favorable trial. -/
def gain (k : ℕ) (c : ℝ) := prob k / 2 * (alpha k / 2 * (Real.exp (-2) / 2 * c) / 2)

lemma gain_pos (k) (hc : 0 < c) : 0 < gain k c := by
  have := alpha_pos k
  have := prob_pos k
  unfold gain
  positivity

namespace Family

/-- Record just those pairs whose weights justify use of the gain in
a given cell. -/
def admitted [MetricSpace V] (Q : Family V Λ) (k : ℕ) (I : Finset ι)
    (x y : ι → V) (p : Λ) : Finset ι :=
  I.filter fun i => x i ∈ Q.cell p ∧ y i ∈ Q.cell p ∧
    alpha k / 2 * Q.size p ≤ Q.weight (x i) ∧
    alpha k / 2 * Q.size p ≤ Q.weight (y i)

variable (P : Family V Λ)

/-- Build the scalar perturbation at a fixed choice of the extra word
and parity. The Lipschitz budget is needed in one direction only. -/
theorem one_trial (gc : G.Connected) (hm : Lengths G m)
    (hl : Local G h l m P I x y c)
    (R : letI := hm.metric gc; P.Refinement k)
    (t : Trial k) :
    letI := hm.metric gc
    ∃ Q : Draw V, (∀ v, Q.mean v = 0) ∧
      (∀ v z, G.Adj v z → h v < h z → ∀ r, Q.f r v - Q.f r z ≤ 3 * distance G m v z) ∧
      (∀ v, (∀ a, v ∉ P.cell a) → ∀ r, Q.f r v = 0) ∧
      ∀ p, ∀ i ∈ (R.F t).admitted k I x y p, Q.Gain (x i) (y i)
        (alpha k / 2 * (Real.exp (-2) / 2 * c) * distance G l (x i) (y i) / 2) := by
  let _ := hm.metric gc
  let F := R.F t
  let J := F.admitted k I x y
  have laws (p : P.Label) :
      ∃ L : Law V, LocalLaw G (F.cell p) h l m (J p) x y c L := by
    refine hl p.2.1 _ (R.sub t p) ?_ (J p) (filter_subset _ _) ?_
    · intro v hv w hw
      exact (R.diam t p v hv w hw).trans (R.cap t p v hv)
    · exact fun i hi => ⟨(mem_filter.mp hi).2.1, (mem_filter.mp hi).2.2.1⟩
  obtain ⟨Q, he, hu, hz, hg⟩ := Draw.cells gc hm F.cell F.size F.weight J x y c
    (alpha k / 2) (by have := alpha_pos k; positivity) F.disj F.pos (R.diam t)
    F.nonneg F.lip (fun _ _ hv => F.le_size hv) (fun _ _ hv _ hw => F.across hv hw)
    laws (fun _ _ hi => (mem_filter.mp hi).2)
  exact ⟨Q, he, hu, fun v hv => hz v fun p h => hv _ (R.sub t p h), hg⟩

/-- Every pair in the input list has a good choice of parity and word.
Its contribution alone gives the stated lower bound in the mixture. -/
theorem draw (gc : G.Connected) (hm : Lengths G m)
    (ex : ¬ Minor (⊤ : SimpleGraph (Fin k)) G)
    (hl : Local G h l m P I x y c)
    (cover : letI := hm.metric gc
             ∀ i ∈ I, 0 < P.weight (x i) ∧
               100000 * dist (x i) (y i) ≤ alpha k * P.weight (x i)) :
    ∃ Q : Draw V, (∀ v, Q.mean v = 0) ∧
      (∀ v z, G.Adj v z → h v < h z → ∀ r, Q.f r v - Q.f r z ≤ 3 * distance G m v z) ∧
      (∀ v, (∀ a, v ∉ P.cell a) → ∀ r, Q.f r v = 0) ∧
      ∀ i ∈ I, Q.Gain (x i) (y i) (gain k c * distance G l (x i) (y i)) := by
  let _ := hm.metric gc
  obtain ⟨R⟩ := refinement gc hm ex P
  choose D he hu hz hg using P.one_trial gc hm hl R
  have hp := (div_pos (prob_pos k) (by norm_num : (0 : ℝ) < 2)).le
  obtain ⟨Q, hQ, hs, hr⟩ := Draw.mixture univ (fun _ : Trial k => prob k / 2)
    (fun _ _ => hp) (trial_total k) D
  refine ⟨Q, ?_, ?_, ?_, ?_⟩
  · intro v
    simp only [hQ, he, mul_zero, sum_const_zero]
  · intro v z e up r
    obtain ⟨t, _, j, hj⟩ := hr r
    rw [hj]
    exact hu t v z e up j
  · intro v hv r
    obtain ⟨t, _, j, hj⟩ := hr r
    rw [hj]
    exact hz t v hv j
  · intro i hi u
    obtain ⟨hw,hd⟩ := cover i hi
    obtain ⟨a,ha,_⟩ := P.inner hw
    obtain ⟨t,p,_,hx,hy,hb⟩ := R.success a _ _ ha hw hd
    have hm : i ∈ (R.F t).admitted k I x y p := mem_filter.mpr ⟨hi,hx,hy,hb⟩
    rw [hs]
    refine le_trans ?_ (single_le_sum
      (f := fun s => prob k / 2 * (D s).spread (x i) (y i) u)
      (fun s _ => mul_nonneg hp ((D s).spread_nonneg _ _ _)) (mem_univ t))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hg t p i hm u) hp)
    unfold gain
    exact le_of_eq (by ring)

#print axioms gain_pos
#print axioms one_trial
#print axioms draw

end Family
end GNRS.Cells
