import Proofs.Combinatorics.GNRSProbePadding
import Proofs.Combinatorics.GNRSCellDraw

/-!
# Passing from the original sampled cells to a refined graph

See `sub:combine` and `sub:unselected` in `Papers/gnrs-article.tex`.
A successful probe specifies a part of the old mesh. Assign each refined
vertex to a mesh point within 1/100. The proof only needs this distance
bound, so there is no choice of tie convention to verify. For demands
of size at least one this preserves the part on the whole required ball.
The original probe is kept, even when vertices have been added to realize
its witness as a path.
-/

noncomputable section
open scoped Classical
namespace GNRS.Changing
open ProbeLaw WitnessTransfer Windows.SelectedCenters Trace SimpleGraph Problem RecordBlocks

variable {X Λ Ω Ψ ι V : Type*} [MetricSpace X] [DecidableEq ι] [Fintype ι]

namespace Setup
variable (D : Setup X Λ Ω Ψ ι) (j n : ℕ) (s : Sample Ω Ψ ι)

/-- The part named by a label in the coarse partition. -/
def part (a : Λ) : Set X :=
  {w | w ∈ D.V ∧ (D.coarse j n).label s.2.1 w = a}

/-- The success event used in computing the probabilities of selection. -/
def Success (x : X) (d : ℝ) : Prop :=
  s ∈ successes D.o x D.V (D.law j n).parts (D.law j n).probe D.a D.A d D.κ (scale j)

/-- The part is determined by any one of its padded mesh points. -/
theorem success_part {x z : X} {d : ℝ} (h : D.Success j n s x d)
    (hz : z ∈ D.V) (hd : dist z x ≤ 100 * D.A * d) :
    let C := D.part j n s ((D.coarse j n).label s.2.1 z)
    localTest D.o x D.V C ((D.law j n).probe s C) D.a D.A d D.κ (scale j) := by
  obtain ⟨C, hc, ht⟩ := h
  obtain ⟨u, _, rfl⟩ := hc
  have he : (D.coarse j n).label s.2.1 z = (D.coarse j n).label s.2.1 u :=
    (ht.2.1 z hz hd).2
  rw [he]
  exact ht

/-- The weights of successful outcomes count each outcome just once. -/
lemma chance_eq (x : X) (d : ℝ) :
    Picked.chance D x d j n =
      ∑ s ∈ (D.law j n).outcomes,
        if D.Success j n s x d then (D.law j n).mass s else 0 := by
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hs : D.Success j n s x d
  · rw [ite_eq_left hs]
    exact Set.indicator_of_mem hs _
  · rw [ite_eq_right hs]
    exact Set.indicator_of_notMem hs _

end Setup

variable {D : Setup X Λ Ω Ψ ι} {G : SimpleGraph V}

/-- A coarse assignment chosen once for the final subdivision. -/
structure Projection (D : Setup X Λ Ω Ψ ι) (N : Network X V G) where
  point : V → X
  mem : ∀ v, point v ∈ D.V
  close : ∀ v, dist (N.pt v) (point v) < 1 / 100

namespace Picked

variable (A : Picked D) {N : Network X V G} (F : Projection D N)
  (t : ℝ) (j n : ℕ) (s : Sample Ω Ψ ι)

/-- Active regions intersected with the assigned coarse parts. -/
def parts : Cells.Family V Λ where
  cell a := {v | A.active t j n (N.pt v) ∧ (D.coarse j n).label s.2.1 (F.point v) = a}
  size _ := D.b * scale j
  unq := fun _ _ _ h₁ h₂ => h₁.2.symm.trans h₂.2
  pos _ := mul_pos D.b_pos (scale_pos j)

variable {t j n s} {v w : V} {a : Λ} {d : ℝ}

lemma test_part (hd : 1 ≤ d) (hs : D.Success j n s (N.pt v) d)
    (hv : v ∈ (A.parts F t j n s).cell a) :
    let C := D.part j n s a
    localTest D.o (N.pt v) D.V C ((D.law j n).probe s C) D.a D.A d D.κ (scale j) := by
  have ha : (D.coarse j n).label s.2.1 (F.point v) = a := hv.2
  rw [← ha]
  apply D.success_part _ _ _ hs (F.mem v)
  rw [dist_comm]
  have h := one_le_mul_of_one_le_of_one_le D.wide hd
  linarith only [F.close v,h]

variable [Fintype V] (gc : G.Connected) (hg : Geodesic N.Piece)

include gc hg

lemma shorter (j : ℕ) (v w : V) : distance G (A.length N j) v w ≤ dist (N.pt v) (N.pt w) := by
  obtain ⟨p, hp⟩ := (original N).shortest gc v w
  rw [← exact_dist N hg, distance_eq hp]
  exact along_walk ((A.lengths N j).dist_zero gc) ((A.lengths N j).triangle gc)
    (fun _ _ e => ((A.lengths N j).dist_le_edge gc e).trans (A.short N j e)) p

/-- Use the success predicate on the initial mesh. Every assigned point
is still inside its original padding radius. -/
theorem ball_part (hJ : 100000 * D.A ≤ D.J * D.b) (hd : 1 ≤ d)
    (hm : (j,n) ∈ A.menu (N.pt v) d t) (hs : D.Success j n s (N.pt v) d)
    (hw : distance G (A.length N j) v w ≤ D.A * d) :
    w ∈ (A.parts F t j n s).cell ((D.coarse j n).label s.2.1 (N.pt v)) := by
  have hd' : 0 < d := zero_lt_one.trans_le hd
  have av := (A.eligible _ _ _ hm).2.1
  refine ⟨A.ball_active N gc hg hJ hd' hm hw, ?_⟩
  have hwide := one_le_mul_of_one_le_of_one_le D.wide hd
  have hz : dist (F.point w) (N.pt v) ≤ 100 * D.A * d := by
    have h := F.close w
    rw [dist_comm] at h
    linarith only [dist_triangle (F.point w) (N.pt w) (N.pt v), h, hwide,
      A.expand N gc hg hd' av hw]
  exact (D.success_part j n s hs (F.mem w) hz).1.2.symm

/-- The first interior weight bounds the whole original demand length
times the prescribed padding constant. -/
theorem first_weight {k : ℕ} (hJ : 100000 * D.A ≤ D.J * D.b)
    (hk : Chop.alpha k * D.A = 100000) (hd : 1 ≤ dist (N.pt v) (N.pt w))
    (hm : (j,n) ∈ A.menu (N.pt v) (dist (N.pt v) (N.pt w)) t)
    (hs : D.Success j n s (N.pt v) (dist (N.pt v) (N.pt w))) :
    letI := (A.lengths N j).metric gc
    0 < (A.parts F t j n s).weight v ∧
      100000 * dist v w ≤ Chop.alpha k * (A.parts F t j n s).weight v := by
  let _ := (A.lengths N j).metric gc
  let d := dist (N.pt v) (N.pt w)
  have hd' : 0 < d := zero_lt_one.trans_le hd
  have hwide := one_le_mul_of_one_le_of_one_le D.wide hd
  have hav := (A.eligible _ _ _ hm).2.1
  have hb : D.A * d ≤ D.b * scale j := by
    have hle := mul_le_of_le_one_left (mul_pos D.b_pos (scale_pos j)).le (A.row_bounds (N.pt v) j).2
    unfold d
    linarith only [A.room hav hd' hJ, hwide, hle]
  have hp : D.A * d ≤ (A.parts F t j n s).weight v := by
    apply (A.parts F t j n s).padded (A.ball_part F gc hg hJ hd hm hs ?_) hb
    · exact fun _ he => A.ball_part F gc hg hJ hd hm hs he.le
    · rw [(A.lengths N j).dist_zero gc]
      exact zero_le_one.trans hwide
  refine ⟨(zero_lt_one.trans_le hwide).trans_le hp, ?_⟩
  calc
    _ ≤ 100000 * d := mul_le_mul_of_nonneg_left (A.shorter gc hg j v w) (by norm_num)
    _ = Chop.alpha k * (D.A * d) := by rw [← mul_assoc, hk]
    _ ≤ _ := mul_le_mul_of_nonneg_left hp (Chop.alpha_pos k).le

#print axioms Setup.success_part
#print axioms Setup.chance_eq
#print axioms test_part
#print axioms shorter
#print axioms ball_part
#print axioms first_weight

end Picked
end GNRS.Changing
