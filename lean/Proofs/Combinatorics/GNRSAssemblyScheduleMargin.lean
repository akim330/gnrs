import Proofs.Combinatorics.GNRSAssemblyScheduleSlopes

/-!
# A common cutoff for all separator draws

The list estimate applies simultaneously to the function values and
increments at all slots. Use a finite upper bound on the distances
and a separate finite upper bound on the absolute height, leaving an
extra diameter at each end of the threshold interval. The cutoff is
chosen before all partitions, coefficient blocks and tested pairs.
-/

noncomputable section
namespace GNRS.Assembly.Schedule
open Slots SimpleGraph Metric Finset

variable {V : Type*} [Fintype V] [PseudoMetricSpace V] {n m k : ℕ}
  {G : SimpleGraph V} {T : Decomposition G n} {h : V → ℝ} {o : V}
  {η L Δ M : ℝ} {J : Finset ℤ}

/-- The relevant exponents are finite even if all positive launch
distances are distinct. Include all the dyadic scales that can be
tested at any endpoint of any branch. -/
theorem scales (T : Decomposition G n) (o : V) :
    ∃ J : Finset ℤ, ∀ b x, 0 < height T o b x →
      ∃ z : J, 2^z.val ≤ height T o b x ∧ height T o b x < 2 * 2^z.val := by
  have cover (p : Fin (n+1) × V) :
      ∃ z : ℤ, 0 < height T o p.1 p.2 →
        2^z ≤ height T o p.1 p.2 ∧ height T o p.1 p.2 < 2 * 2^z := by
    by_cases pos : 0 < height T o p.1 p.2
    · obtain ⟨z,lo,hi⟩ := exists_mem_Ico_zpow pos (show (1:ℝ) < 2 by norm_num)
      refine ⟨z,fun _ => ⟨lo,?_⟩⟩
      simpa only [zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),zpow_one,mul_comm] using hi
    · exact ⟨0,fun h => (pos h).elim⟩
  choose z bounds using cover
  exact ⟨univ.image z, fun b x pos =>
    ⟨⟨z (b,x),mem_image_of_mem _ (mem_univ _)⟩,bounds (b,x) pos⟩⟩

namespace Plan
variable (D : Plan T m h o) (v : Fin (n+1) → V → ℝ)

/-- The ordinary preparation supplied to the sampler, with extra
margin for the two cutoff breakpoints. -/
structure Ready (M Δ : ℝ) : Prop where
  prepared : Prepared T M h dist (D.table v) (D.changed v)
  room : ∀ b x, |D.level v b x| + Δ ≤ M

variable {D v}

omit [Fintype V] in
/-- Both endpoint gaps are controlled before any conditioning. -/
theorem Ready.ends (e : D.Ready v M Δ) (b : Fin (n+1)) (x : V)
    {r : ℝ} (rΔ : r ≤ Δ) : r ≤ |D.level v b x - (-M)| ∧ r ≤ |D.level v b x - M| := by
  have bound := e.room b x
  constructor
  · apply le_trans _ (le_abs_self _)
    linarith only [rΔ,bound,neg_le_abs (D.level v b x)]
  · apply le_trans _ (neg_le_abs _)
    linarith only [rΔ,bound,le_abs_self (D.level v b x)]

omit [Fintype V] in
/-- A test at the endpoint can move back to the retirement station
for a loss at most twice the ambient distance. -/
theorem Ready.move (e : D.Ready v M Δ) (hh : ∀ x y, |h x - h y| ≤ dist x y)
    (b : Fin (n+1)) (x y : V) :
    |D.level v b x - D.level v b y| ≤ 2 * dist x y := by
  simp only [level,plus,Pi.add_apply,add_sub_add_comm,two_mul]
  exact (abs_add_le ..).trans (add_le_add (hh x y)
    (e.prepared.lip b (D.chosen v b).1 x y))

variable (D)

/-- The same `M` and `Δ` work for all draws of the entire launch table.
A zero on each nonempty launch station bounds the magnitude of that
perturbation by its Lipschitz constant times the diameter. -/
theorem cutoff (P : Pieces T k) (he : 0 ≤ η) (hL : 0 < L)
    (scale : ((m : ℝ) - 1) * (3/L) ≤ 1) :
    ∃ M Δ : ℝ, 0 ≤ M ∧ 0 ≤ Δ ∧ (∀ x y : V, dist x y ≤ Δ) ∧
      ∀ (label : ℤ → V → V) (w : Fin (n+1) → Block V J (max 1 k)),
        D.Ready (perturb T o label η L w) M Δ := by
  obtain ⟨d,hd⟩ := (Set.finite_range (fun p : V × V => dist p.1 p.2)).bddAbove
  let Δ := max 0 d
  have diam (x y : V) : dist x y ≤ Δ := le_max_of_le_right (hd ⟨(x,y),rfl⟩)
  have nn : 0 ≤ Δ := le_max_left ..
  let A := 3/L * Δ
  have slope : 0 ≤ 3/L := by positivity
  have hA : 0 ≤ A := mul_nonneg slope nn
  obtain ⟨c,hc⟩ := (Set.finite_range (fun x => |h x| + ((m : ℝ) - 1) * A)).bddAbove
  let B := max 0 c
  have room (x) : |h x| + ((m : ℝ) - 1) * A ≤ B := le_max_of_le_right (hc ⟨x,rfl⟩)
  refine ⟨B + Δ,Δ,add_nonneg (le_max_left ..) nn,nn,diam,?_⟩
  intro label w
  let v := perturb T o label η L w
  have zero (b) (x) (hx : x ∈ T.launchSet o b) : v b x = 0 :=
    perturb_zero label he L w b x hx
  have lip := perturb_lip T o label he hL w
  have mag (b x) : |v b x| ≤ A := by
    obtain ⟨y,hy⟩ := Decomposition.launch_nonempty P o b
    have val : |v b x - v b y| ≤ 3 / L * dist x y := lip b x y
    rw [zero b y hy,sub_zero] at val
    exact val.trans (mul_le_mul_of_nonneg_left (diam x y) slope)
  have prep := D.prepared v slope hA scale room zero mag lip
  refine ⟨D.prepared v slope hA scale (fun x => (room x).trans (le_add_of_nonneg_right nn))
    zero mag lip,?_⟩
  intro b x
  exact add_le_add ((prep.room b).1 (D.chosen v b).1 x) le_rfl

#print axioms scales
#print axioms Ready.ends
#print axioms Ready.move
#print axioms cutoff
end Plan
end GNRS.Assembly.Schedule
