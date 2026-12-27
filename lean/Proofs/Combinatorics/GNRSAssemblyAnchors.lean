import Proofs.Combinatorics.GNRSAssemblyPadded

/-!
# Temporary laws for distances to exceptional vertices

The first auxiliary case in §7 of `Papers/gnrs-article.tex`. Number
the points of the input and exceptional set separately in each bag.
Use the same uniform index throughout the tree, with an extra index
for distance to the entire set. Each tested pair needs only one of
these indices, so correlation across bags is immaterial.
-/

noncomputable section
namespace GNRS.Assembly.Slots
open SimpleGraph Problem Runs Finset Metric
open scoped Classical
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {l : V → V → ℝ} {h : V → ℝ}
  {k n B : ℕ}

/-- The gain from a single 1-Lipschitz temporary scalar. Reusing
the run-law table size avoids a second slot-count convention. -/
def gainFactor (k : ℕ) := 2 / ((runCount k : ℝ) * (runCount k - 1))

lemma gainFactor_pos (k : ℕ) : 0 < gainFactor k := by
  have hm : 1 < (runCount k : ℝ) := by exact_mod_cast runCount_gt k
  have hb := sub_pos.mpr hm
  unfold gainFactor
  positivity

/-- Any set containing the input gives a suitable scalar by taking
distance to the set in the host metric. -/
theorem distances (T : Decomposition G n) (P : Pieces T k) (gc : G.Connected)
    (hl : Lengths G l) (hh : ∀ x y, |h x - h y| ≤ distance G l x y)
    (S : Fin (n+1) → Set V) (sub : ∀ i, T.input i ⊆ S i) :
    let _ := hl.metric gc
    ∃ L : Law V, Fits (distance G l) h L ∧
      ∀ b, ∀ x ∈ T.bag b, ∀ y ∈ T.bag b,
        gainFactor k * |infDist x (S b) - infDist y (S b)| ≤ L.cost x y := by
  let _ := hl.metric gc
  have count : (Nat.factorial k)^2 < runCount k := by unfold runCount; omega
  obtain ⟨L,fit,keep⟩ := temporary_contractions T P.small gc hl hh count
    (fun b x => infDist x (S b)) (fun b _ hx => infDist_zero_of_mem (sub b hx)) (by
      intro b x y
      rw [← Real.dist_eq]
      change _ ≤ dist x y
      simpa only [NNReal.coe_one,one_mul] using (lipschitz_infDist_pt (s := S b)).dist_le_mul x y)
  refine ⟨L,fit,?_⟩
  intro b x hx y hy
  rw [gainFactor,div_mul_eq_mul_div]
  exact keep b x hx y hy

omit [Fintype V] in
/-- Uniform mixture of whole laws with a separate lower estimate
from each index. The denominator is the number of choices per bag. -/
theorem pool {I : Type} [Fintype I] [Nonempty I] {d : V → V → ℝ}
    (L : I → Law V) (fit : ∀ i, Fits d h (L i)) :
    ∃ R : Law V, Fits d h R ∧
      ∀ i x y, (L i).cost x y / Fintype.card I ≤ R.cost x y := by
  let w (_ : I) := 1 / (Fintype.card I : ℝ)
  have pos (i) : 0 ≤ w i := by unfold w; positivity
  have one : ∑ i, w i = 1 := by simp [w,Fintype.card_ne_zero]
  refine ⟨_,Fits.average w pos one L fit,?_⟩
  intro i x y
  rw [Sampling.cost_mixture]
  have e := single_le_sum (f := fun t => w t * (L t).cost x y)
    (fun t _ => mul_nonneg (pos t) ((L t).nonneg x y)) (mem_univ i)
  rwa [show (L i).cost x y / Fintype.card I = w i * (L i).cost x y by unfold w; ring]

/-- Include one choice for the whole set, then a choice for every
anchor. Repeated anchors in different bags need no consistent number. -/
private lemma sets (X Q : Set V) (sub : X ⊆ Q) (bound : Q.ncard ≤ B) :
    ∃ S : Fin (B+1) → Set V, (∀ j, X ⊆ S j) ∧ S 0 = Q ∧
      ∀ z ∈ Q, ∃ j, S j = insert z X := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Q) (β := Fin B)
    (by rw [Set.fintypeCard_eq_ncard,Fintype.card_fin]; exact bound)
  let S := Fin.cases (motive := fun _ : Fin (B+1) => Set V) Q
    (fun j => X ∪ {v | ∃ t : Q, e t = j ∧ v = t.val})
  refine ⟨S,?_,rfl,?_⟩
  · intro j
    cases j using Fin.cases
    · exact sub
    · exact Set.subset_union_left
  intro z hz
  refine ⟨(e ⟨z,hz⟩).succ,?_⟩
  ext v
  simp [S,e.injective.eq_iff]
  by_cases hv : v = z <;> simp [hv,hz]

omit [Fintype V] in
/-- The distance gap given by a nearby anchor, also valid at the
empty input of the root. -/
lemma anchor_gap [PseudoMetricSpace V] {X : Set V} {x y z : V}
    (away : Away dist X x (dist x y / 16)) (near : dist y z ≤ dist x y / 64) :
    3 * dist x y / 64 ≤ |infDist x (insert z X) - infDist y (insert z X)| := by
  have hx : dist x y / 16 ≤ infDist x (insert z X) := by
    apply (le_infDist (Set.insert_nonempty ..)).mpr
    intro t ht
    rcases ht with eq | ht
    · subst t
      linarith only [dist_triangle x z y,dist_comm z y,near,dist_nonneg (x := x) (y := y)]
    · exact away t ht
  have hy : infDist y (insert z X) ≤ dist y z := infDist_le_dist_of_mem (Set.mem_insert ..)
  exact le_trans (by linarith only [hx,hy,near]) (le_abs_self _)

#print axioms gainFactor_pos
#print axioms distances
#print axioms pool
#print axioms anchor_gap

/-- A loss depending only on the adhesion and anchor counts. -/
def anchorFactor (k B : ℕ) := gainFactor k / 1024 / ((B : ℝ) + 1)

lemma anchorFactor_pos (k B : ℕ) : 0 < anchorFactor k B := by
  unfold anchorFactor
  have pos := gainFactor_pos k
  positivity

/-- Simultaneous near-anchor estimate. The same law covers pairs
whose distances to the whole anchor set differ appreciably. -/
theorem anchors (T : Decomposition G n) (P : Pieces T k) (gc : G.Connected)
    (hl : Lengths G l) (hh : ∀ x y, |h x - h y| ≤ distance G l x y)
    (Q : Fin (n+1) → Set V) (sub : ∀ b, T.input b ⊆ Q b)
    (bound : ∀ b, (Q b).ncard ≤ B) :
    let _ := hl.metric gc
    ∃ L : Law V, Fits (distance G l) h L ∧
      ∀ b, ∀ x ∈ T.bag b, ∀ y ∈ T.bag b, Away dist (T.input b) x (dist x y / 16) →
        ((∃ z ∈ Q b, dist y z ≤ dist x y / 64) ∨
          dist x y / 1024 ≤ |infDist x (Q b) - infDist y (Q b)|) →
        anchorFactor k B * dist x y ≤ L.cost x y := by
  let _ := hl.metric gc
  choose S covers whole point using fun b => sets _ _ (sub b) (bound b)
  choose L fit keep using fun j =>
    distances T P gc hl hh (fun b => S b j) (fun b => covers b j)
  obtain ⟨R,ok,each⟩ := pool L fit
  refine ⟨R,ok,?_⟩
  intro b x hx y hy away test
  have witness : ∃ j, dist x y / 1024 ≤ |infDist x (S b j) - infDist y (S b j)| := by
    rcases test with ⟨z,hz,near⟩ | large
    · obtain ⟨j,eq⟩ := point b z hz
      refine ⟨j,?_⟩
      rw [eq]
      exact le_trans (by linarith only [dist_nonneg (x := x) (y := y)]) (anchor_gap away near)
    · exact ⟨0,by rwa [whole]⟩
  obtain ⟨j,gap⟩ := witness
  have row := (mul_le_mul_of_nonneg_left gap (gainFactor_pos k).le).trans (keep j b x hx y hy)
  have selected := each j x y
  rw [Fintype.card_fin,Nat.cast_add,Nat.cast_one] at selected
  apply le_trans _ selected
  rw [anchorFactor,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  convert row using 1
  ring

#print axioms anchorFactor_pos
#print axioms anchors
end GNRS.Assembly.Slots
