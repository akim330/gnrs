import Proofs.Combinatorics.GNRSAssemblyAnchors
import Proofs.Combinatorics.GNRSCellBands

/-!
# Direct estimates at intermediate distances

The second temporary law of §7 of `Papers/gnrs-article.tex`. At each
parity form one set from all the marked parts in the corresponding
disjoint open bands. Apply the temporary law to distance to that set
together with the anchors. The whole-set distance in the first
temporary law already treats pairs whose depths differ much.
-/

noncomputable section
namespace GNRS.Assembly.Slots
open SimpleGraph Problem Runs Finset Metric Cells Draws
open scoped Classical
variable {V : Type*} {α π τ : ℝ}

section
variable [PseudoMetricSpace V] {Q : Set V} {x y : V} {j : ℤ}

/-- One scale per possible center suffices to test all pairs. -/
def bandIndex (Q : Set V) (x : V) : ℤ :=
  if pos : 0 < infDist x Q then (middle pos).choose else 0

lemma bandIndex_spec (pos : 0 < infDist y Q) :
    4 * rad (bandIndex Q y) / 3 ≤ infDist y Q ∧
    infDist y Q ≤ 8 * rad (bandIndex Q y) / 3 := by
  rw [bandIndex,dite_eq_left pos]
  exact (middle pos).choose_spec

/-- Points marked on one parity, and all anchors. Distance to this
set automatically vanishes on every input contained in `Q`. -/
def markedBands (Q : Set V) (Z : ℤ → Set V) (p : Bool) : Set V :=
  Q ∪ {v | ∃ j, parity j = p ∧ infDist v Q ∈ Set.Ioo (rad j) (4 * rad j) ∧ v ∈ Z j}

/-- If the second endpoint is centered in the band, the depth test
puts the first one in the same band. The whole padded ball stays in
that band. Disjointness prevents another scale from marking its points. -/
lemma band_gap (ha : 0 < α) (ha' : α ≤ 1) (ht : 0 < τ) (ht' : τ ≤ 1)
    (low : dist x y / 64 ≤ infDist y Q)
    (close : |infDist x Q - infDist y Q| ≤ dist x y / 1024)
    (left : 4 * rad j / 3 ≤ infDist y Q) (right : infDist y Q ≤ 8 * rad j / 3)
    (Z : ℤ → Set V) (hit : Hit dist (α * (τ / 4 * rad j)) y x (Z j)) :
    α * τ / 1024 * dist x y ≤
      |infDist x (markedBands Q Z (parity j)) - infDist y (markedBands Q Z (parity j))| := by
  have hr := rad_pos j
  have xin : infDist x Q ∈ Set.Ioo (rad j) (4 * rad j) := by
    obtain ⟨c₁,c₂⟩ := abs_le.mp close
    constructor <;> linarith only [left,right,hr,low,c₁,c₂]
  have hx : x ∈ markedBands Q Z (parity j) := Or.inr ⟨j,rfl,xin,hit.1⟩
  rw [infDist_zero_of_mem hx,zero_sub,abs_neg,abs_of_nonneg infDist_nonneg]
  have small : α * (τ / 4 * rad j) ≤ rad j / 4 := by
    apply (mul_le_of_le_one_left (by positivity) ha').trans
    linarith only [mul_le_mul_of_nonneg_right ht' hr.le]
  apply le_trans _ (show α * (τ / 4 * rad j) ≤ infDist y (markedBands Q Z (parity j)) from ?_)
  · have size : dist x y ≤ 256 * rad j := by linarith only [right,low,hr]
    linarith only [mul_le_mul_of_nonneg_left size (mul_pos ha ht).le]
  apply (le_infDist (show (markedBands Q Z (parity j)).Nonempty from ⟨x,hx⟩)).mpr
  intro z hz
  rcases hz with hz | ⟨a,eq,zin,mark⟩
  · exact (show α * (τ / 4 * rad j) ≤ infDist y Q by linarith only [left,small,hr]).trans
      (infDist_le_dist_of_mem hz)
  apply le_of_not_gt
  intro near
  have localBand : infDist z Q ∈ Set.Ioo (rad j) (4 * rad j) := by
    have lip := (lipschitz_infDist_pt (s := Q)).dist_le_mul y z
    rw [Real.dist_eq,NNReal.coe_one,one_mul] at lip
    obtain ⟨c₁,c₂⟩ := abs_le.mp lip
    constructor <;> linarith only [left,right,hr,near,small,c₁,c₂]
  have eqj := Cells.same zin localBand eq
  subst a
  exact hit.2 z near.le mark

end

#print axioms bandIndex_spec
#print axioms band_gap

/-- Product of the temporary gain, the good row probability, the
guaranteed relative gap, and the probability of the correct parity. -/
def bandFactor (k : ℕ) (α π τ : ℝ) := (π/4) * (gainFactor k * (α*τ/1024)) / 2

lemma bandFactor_pos (k : ℕ) (ha : 0 < α) (hp : 0 < π) (ht : 0 < τ) :
    0 < bandFactor k α π τ := by
  unfold bandFactor
  have hg := gainFactor_pos k
  positivity

#print axioms bandFactor_pos

variable [Fintype V] {G : SimpleGraph V} {l : V → V → ℝ} {h : V → ℝ} {k n : ℕ}

/-- One temporary distance law aggregated over parities and over all
padded draws. There is no dependence on the number of occupied bands. -/
theorem bands (T : Decomposition G n) (P : Pieces T k) (gc : G.Connected)
    (hl : Lengths G l) (hh : ∀ x y, |h x - h y| ≤ distance G l x y)
    (Q : Fin (n+1) → Set V) (sub : ∀ b, T.input b ⊆ Q b)
    (pad : Padding (distance G l) α π) (ha : 0 < α) (ha' : α ≤ 1)
    (ht : 0 < τ) (ht' : τ ≤ 1) :
    let _ := hl.metric gc
    ∃ R : Law V, Fits (distance G l) h R ∧
      ∀ b, ∀ x ∈ T.bag b, ∀ y ∈ T.bag b, 0 < dist x y →
        dist x y / 64 ≤ infDist y (Q b) → τ * infDist y (Q b) < dist x y →
        |infDist x (Q b) - infDist y (Q b)| ≤ dist x y / 1024 →
        bandFactor k α π τ * dist x y ≤ R.cost x y := by
  let _ := hl.metric gc
  let J := univ.image fun t : Fin (n+1) × V => bandIndex (Q t.1) t.2
  obtain ⟨Ω,fin,w,Z,pos,one,good⟩ := simultaneous pad J (by positivity : 0 < τ / 4)
  choose L fit keep using fun p i =>
    distances T P gc hl hh (fun b => markedBands (Q b) (Z i) p)
      (fun b _ hx => Or.inl (sub b hx))
  let A (p : Bool) := Sampling.mixture w pos (fun _ => id) (L p)
  obtain ⟨R,ok,each⟩ := pool A (fun p => Fits.average w pos one _ (fit p))
  refine ⟨R,ok,?_⟩
  intro b x hx y hy hd low high close
  let j := bandIndex (Q b) y
  have mem : j ∈ J := mem_image.mpr ⟨(b,y),mem_univ _,rfl⟩
  have depths := bandIndex_spec ((div_pos hd (by norm_num)).trans_le low)
  have left : 4 * rad j / 3 ≤ infDist y (Q b) := depths.1
  have far : τ / 4 * rad j < dist y x := by
    rw [dist_comm]
    linarith only [high,mul_le_mul_of_nonneg_left left ht.le,mul_pos ht (rad_pos j)]
  let event (i) := Hit dist (α * (τ / 4 * rad j)) y x (Z i j)
  have mass : π/4 ≤ ∑ i, w i * (if event i then 1 else 0) := good j mem y x far
  let c := gainFactor k * (α * τ / 1024 * dist x y)
  have gain : π/4 * c ≤ (A (parity j)).cost x y := by
    have hg := gainFactor_pos k
    apply (mul_le_mul_of_nonneg_right mass (by unfold c; positivity : 0 ≤ c)).trans
    rw [sum_mul]
    unfold A
    rw [Sampling.cost_mixture]
    apply sum_le_sum
    intro i _
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (pos i)
    by_cases hit : event i
    · rw [ite_eq_left hit,one_mul]
      have gap := band_gap ha ha' ht ht' low close left depths.2 (Z i) hit
      exact (mul_le_mul_of_nonneg_left gap hg.le).trans (keep (parity j) i b x hx y hy)
    · rw [ite_eq_right hit,zero_mul]
      exact (L (parity j) i).nonneg x y
  apply le_trans _ (each (parity j) x y)
  rw [Fintype.card_bool,Nat.cast_ofNat]
  apply le_trans _ (div_le_div_of_nonneg_right gain (by norm_num : (0:ℝ) ≤ 2))
  unfold bandFactor c
  exact le_of_eq (by ring)

#print axioms bands
end GNRS.Assembly.Slots
