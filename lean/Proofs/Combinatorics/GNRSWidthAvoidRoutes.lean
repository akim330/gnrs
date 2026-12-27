module

public import Proofs.Combinatorics.GNRSWidthAvoidPair
public import Proofs.Combinatorics.GNRSWidthAvoidTemporary
public import Proofs.Combinatorics.GNRSWidthAvoidRun

/-!
# Direct and frozen estimates for one common-bag schedule

The geometric part of `sub:widthbag` in `Papers/gnrs-article.tex`.
Give the schedule all temporary and run experiments in advance, even
for scales that will not be launched. Each active scale is tested
against its actual run start. The two lower bounds belong to a single
law, so the final common-pair argument needs no additional averaging.
-/

@[expose] public section

noncomputable section
open scoped Classical
namespace GNRS.Width.Display
open SimpleGraph Problem Assembly Runs Avoid Chop Metric

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {n k N : ℕ} {l : V → V → ℝ}
  {T : Decomposition G n} {a α γ : ℝ} {h : V → ℝ} (P : Display T l h k a)

theorem away_le {B : Set V} {x : V} {s : ℝ} (away : Away (distance G l) B x s)
    (hb : B.Nonempty) : s ≤ P.toBag B x := by
  let _ := P.hl.metric P.gc
  exact (le_infDist hb).mpr away

/-- Realize the direct and frozen schedule tests on actual recording
stations. Here `γ` is the relative partition diameter for the run. -/
theorem pair_routes (pieces : Pieces T k)
    (engine : P.PairEngine α N (4 * k.choose 2))
    (cfgT : Parameters k (perScale k a) (α/16) 1 (1/2))
    (cfgF : Parameters k (perScale k a) (α*radius k*γ/2) 1 (1/2))
    (ha : 0 < α) (small : α ≤ 1) (hg : 0 < γ) (hg' : γ ≤ 1/8) :
    ∃ L : Law P.X, P.Compatible L ∧
      T.Direct (distance G l) (P.restrict L).cost ((1/(k:ℝ) * (1/2)) * cfgT.δ / N) ∧
      T.Frozen (distance G l) (P.restrict L).cost γ (prob (k+1) * (1/2) * cfgF.δ / N) := by
  have sub (i : Fin (n+1)) : T.input i ⊆ T.bag i := by
    unfold Decomposition.input
    split
    · exact Set.empty_subset _
    · exact Set.inter_subset_left
  choose active size spec using T.active_scales pieces (geodesic_distance P.hl P.gc)
  choose U goodU temp using fun i => P.temporary cfgT ha small (sub i)
  choose W goodW run using fun i (z : ℤ) =>
    P.run cfgF ha small hg hg' (show (0:ℝ) < 2^z by positivity) (sub i)
  let Q (i : Fin (n+1)) (e : Option ℤ) := e.elim (U i) (W i)
  have good (i : Fin (n+1)) (e : Option ℤ) :
      (Q i e).All (Free P.D (P.record (T.input i))) := by
    cases e with
    | none => exact goodU i
    | some z => exact goodW i z
  obtain ⟨L,fit,test⟩ := engine active size spec Q good
  let D := (P.restrict L).cost
  have direct (i) (x : V) (hx : x ∈ T.bag i) (y : V) (hy : y ∈ T.bag i)
      (pos : 0 < distance G l x y) (far : Away (distance G l) (T.input i) x
        (distance G l x y / 16)) :
      ((1/(k:ℝ) * (1/2)) * cfgT.δ / N) * distance G l x y ≤ D x y := by
    have h := test i none (by simp) x hx y hy (cfgT.δ*distance G l x y)
      (1/(k:ℝ)*(1/2)) (mul_pos cfgT.positive pos)
      (mul_le_of_le_one_left pos.le cfgT.small)
      (fun h0 base => temp i h0 base x y hy pos (P.away_le far))
    refine le_trans ?_ h
    exact le_of_eq (by ring)
  have frozen (i) (z : ℤ) (onScale : Active (distance G l) (T.input i) (2^z))
      (x : V) (hx : x ∈ T.bag i) (y : V) (hy : y ∈ T.bag i)
      (lo : 2^z ≤ distance G l x y) (hi : distance G l x y < 2 * (2:ℝ)^z)
      (far : Away (distance G l) (T.input (T.runStart (distance G l) (2^z) i)) x
        (γ * 2^z)) :
      (prob (k+1) * (1/2) * cfgF.δ / N) * distance G l x y ≤ D x y := by
    let j := T.runStart (distance G l) (2^z) i
    have mem : ∀ z', some z = some z' → z' ∈ active i := by
      rintro z' eq
      rw [← Option.some.inj eq]
      exact (spec i z).mpr onScale
    obtain ⟨w,hw,_⟩ := (T.runStart_spec onScale).2.1
    have pos := (show (0:ℝ) < 2^z by positivity).trans_le lo
    have h := test i (some z) mem x hx y hy (cfgF.δ*distance G l x y)
      (prob (k+1)*(1/2)) (mul_pos cfgF.positive pos)
      (mul_le_of_le_one_left pos.le cfgF.small)
      (fun h0 base => run j z h0 base x y lo hi.le (P.away_le far ⟨w,hw⟩))
    refine le_trans ?_ h
    exact le_of_eq (by ring)
  refine ⟨L,fit,?_,?_⟩
  · intro i x hx y hy pos far
    rcases far with fx | fy
    · exact direct i x hx y hy pos fx
    rw [P.hl.dist_symm P.gc x y] at pos fy ⊢
    rw [Law.symm]
    exact direct i y hy x hx pos fy
  intro i z live x hx y hy lo hi _ far
  rcases far with fx | fy
  · exact frozen i z live x hx y hy lo hi fx
  rw [P.hl.dist_symm P.gc x y] at lo hi ⊢
  rw [Law.symm]
  exact frozen i z live y hy x hx lo hi fy

end GNRS.Width.Display
