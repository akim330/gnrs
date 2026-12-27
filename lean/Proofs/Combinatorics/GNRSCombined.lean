import Proofs.Combinatorics.GNRSProbeDraw
import Proofs.Combinatorics.GNRSDrawCover
import Proofs.Combinatorics.GNRSDrawSelected
import Proofs.Combinatorics.GNRSDrawHeight

/-!
# One law for a finite list of normalized demands

Combine the two alternatives in §§6.3–6.4 of `Papers/gnrs-article.tex`
on one network with its original height. The hypotheses needed in
addition to the successful probe witnesses are one common edge estimate,
the assignment to the original level list, and the radial walk law.
Both the selected and the unselected alternatives use the actual centers
obtained by descending selection.
-/

noncomputable section
open scoped Classical
namespace GNRS.Changing.Picked
open Trace SimpleGraph Problem Assembly RecordBlocks Finset

variable {X Λ Ω Ψ ι V α : Type*} [MetricSpace X] [DecidableEq ι] [Fintype ι]
  {D : Setup X Λ Ω Ψ ι} {G : SimpleGraph V}

/-- Edge hypothesis `eq:edge`. Every shift works on this same network. -/
def Budget (A : Picked D) (N : Network X V G) (K : ℝ) : Prop :=
  ∀ t v z, G.Adj v z →
    (∑ j ∈ D.levels with Shifts.active D.levels A.centers D.b t (N.pt v) j ∨
        Shifts.active D.levels A.centers D.b t (N.pt z) j, distance G (A.length N j) v z) ≤
      K * N.len v z

/-- The two lower factors before mixing. -/
def unselectedFactor (k : ℕ) (a H K c : ℝ) :=
  Draw.factor K (6 * (H + 2)) (Cells.gain k (c * (a / 8 / 8000) / 3))

def bothFactor (k : ℕ) (a b H K c : ℝ) :=
  min (selectedFactor k b K) (unselectedFactor k a H K c) / 2

lemma bothFactor_pos (k : ℕ) {a b H K c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hh : 0 < H) (hk : 0 < K) (hc : 0 < c) :
    0 < bothFactor k a b H K c :=
  div_pos (lt_min (selectedFactor_pos k hb hk)
    (Draw.factor_pos hk (by positivity) (Cells.gain_pos k (by positivity)))) (by norm_num)

namespace Tests
variable [Fintype Λ] [Fintype V] {A : Picked D} {N : Network X V G}
  {I : Finset α} {x y : α → V} {k : ℕ} {θ c K : ℝ}
  (B : Tests A N I x y k θ c) (hc : 0 < c) (hK : 0 < K) (budget : A.Budget N K)
include B hc hK budget

/-- Combine the shifts and all the original sampled laws. The terms
on the shorter metric are used only at active vertices. -/
theorem unselected {J : Finset α} (sub : J ⊆ I)
    (hn : ∀ i ∈ J, ¬ A.Selected (N.pt (x i)) (demand N x y i)) :
    ∃ P : Draw V, (∀ v, P.mean v = N.height v) ∧
      (∀ v z, G.Adj v z → N.height v < N.height z → ∀ r, P.f r v ≤ P.f r z) ∧
      ∀ i ∈ J, P.Gain (x i) (y i) (unselectedFactor k D.a D.H K c * demand N x y i) := by
  obtain ⟨S,w,hw,ht,hm⟩ := A.simultaneous J (fun i => N.pt (x i)) (demand N x y) hn
  have hB : 0 < 6 * (D.H + 2) := by linarith only [D.H_ge]
  have ha := D.tilt
  have hg := Cells.gain_pos k (show 0 < c * (D.a / 8 / 8000) / 3 by positivity)
  refine Draw.cover G N.height D.levels D.tests (fun j => distance G (A.length N j))
    S w hw ht (fun t v => Shifts.active D.levels A.centers D.b t (N.pt v))
    (fun t j n => {v | A.active t j n (N.pt v)}) J x y (demand N x y)
    (fun _ _ => dist_nonneg)
    (fun i => chance D (N.pt (x i)) (demand N x y i))
    (fun i => A.menu (N.pt (x i)) (demand N x y i)) K _ _ hK hB hg.le
    (fun j _ => (A.lengths N j).dist_nonneg B.gc)
    (fun _ _ _ _ _ _ _ h => h.1) (fun _ _ _ _ _ => A.active_count ..) ?_
    (fun _ _ _ _ => A.within ..) (fun _ _ _ _ => A.menu_count ..) hm ?_
  · intro t _ v z e up
    have he : N.len v z = N.height z - N.height v :=
      (N.tight _ _ e).trans (abs_of_pos (sub_pos.mpr up))
    rw [← he]
    refine le_trans (le_of_eq ?_) (budget t v z e)
    exact sum_congr (by congr) (fun _ _ => rfl)
  · intro t _ j hj n hn
    obtain ⟨P,hp,he,hs,hd⟩ := B.draw t hj hn
    exact ⟨P,hp,he,hs,fun i hi => hd i (sub hi)⟩

/-- One law with exactly the original one-mass differences, paying all
listed demands. The assumption on the level list includes every demand
regardless of which alternative of the selection test it satisfies. -/
theorem combined
    (listed : ∀ i ∈ I, ∃ j ∈ D.levels, (N.pt (x i), demand N x y i) ∈ A.demands j) :
    ∃ L : Law V,
      (∀ v z, L.oneMass v - L.oneMass z = N.height v - N.height z) ∧
      (∀ v z, L.cost v z ≤ dist (N.pt v) (N.pt z)) ∧
      ∀ i ∈ I, bothFactor k D.a D.b D.H K c * demand N x y i ≤ L.cost (x i) (y i) := by
  let J := I.filter fun i => ¬ A.Selected (N.pt (x i)) (demand N x y i)
  obtain ⟨P,hp,up,lp⟩ := B.unselected hc hK budget
    (show J ⊆ I from filter_subset _ _) (fun _ hi => (mem_filter.mp hi).2)
  obtain ⟨Q,hq,uq,lq⟩ := A.selected_law N B.gc B.hg B.ex B.bounds.radius
    B.bounds.error K hK (budget 0)
  let T : Tight G := ⟨B.gc,N.len,N.height,N.pos,N.tight⟩
  obtain ⟨L,hm,hu,hl⟩ := Draw.height_pair T P Q hp hq up uq
  refine ⟨L,hm,fun v z => (hu v z).trans_eq (exact_dist N B.hg _ _),?_⟩
  intro i hi
  have hd : 0 ≤ demand N x y i := dist_nonneg
  unfold bothFactor
  rw [div_mul_eq_mul_div]
  apply hl
  by_cases hs : A.Selected (N.pt (x i)) (demand N x y i)
  · obtain ⟨j, hj, hm⟩ := listed i hi
    have hcenter : N.pt (x i) ∈ A.centers j :=
      (A.selected j hj _).mpr ⟨_,hm,hs⟩
    obtain ⟨_,h₁,h₂⟩ := A.sized j hj _ _ hm
    exact .inr ((lq j hj (x i) (y i) hcenter h₁ h₂.le).mono
      (mul_le_mul_of_nonneg_right (min_le_left _ _) hd))
  · exact .inl ((lp i (mem_filter.mpr ⟨hi,hs⟩)).mono
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hd))

#print axioms bothFactor_pos
#print axioms unselected
#print axioms combined

end Tests
end GNRS.Changing.Picked
