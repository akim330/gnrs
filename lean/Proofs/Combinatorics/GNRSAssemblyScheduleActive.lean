import Proofs.Combinatorics.GNRSAssemblyTree
import Proofs.Combinatorics.ScaleRuns
import Mathlib.Data.Int.Interval

/-!
# Active scales on the tree of pieces

The input of each nonroot bag is the adhesion to its parent. For each
active dyadic scale, follow the parent pointers to the start of the
uninterrupted run of activity. The scale budget is four per unordered
input pair, including the endpoints of the closed activity interval.

In `lem:common` of §7 of `Papers/gnrs-article.tex`, the estimate for
a pair near that run's launching input comes from the *parent* of the
launch. No lower estimate is iterated over the run. We use the predicates
and inactive-input comparison of `ScaleRuns`, here keeping the two
pseudometrics separate and working on an actual decomposition.
-/

noncomputable section
namespace GNRS.Assembly
open Problem Runs Facial SimpleGraph Finset

variable {V : Type*} {G : SimpleGraph V} {d : V → V → ℝ} {n k : ℕ}

/-- The original distance on a positively weighted connected finite graph
has the first-edge property used in the inactive-input comparison. -/
theorem geodesic_distance [Fintype V] {l : V → V → ℝ} (hl : Lengths G l)
    (gc : G.Connected) : Geodesic G (distance G l) := by
  refine ⟨hl.dist_zero gc,hl.dist_symm gc,hl.triangle gc,?_⟩
  intro x y ne
  obtain ⟨p,hp⟩ := hl.shortest gc x y
  cases p with
  | nil => exact (ne rfl).elim
  | @cons _ z _ e rest =>
    have eq := distance_eq hp
    rw [Signed.cost_cons] at eq
    have tight : distance G l x y = distance G l x z + distance G l z y :=
      le_antisymm (hl.triangle gc x z y) ((add_le_add (hl.dist_le_edge gc e)
        (hl.dist_le gc rest)).trans eq.ge)
    exact ⟨z,e,by linarith only [tight,hl.dist_pos gc e.ne],tight⟩

/-- A distance in the dyadic annulus of exponent `a` can be active only at
exponents from `a-2` through `a+1`. At zero no scale is possible. -/
private theorem four_scales (r : ℝ) :
    ∃ L : Finset ℤ, L.card ≤ 4 ∧
      ∀ z : ℤ, (2:ℝ)^z / 2 ≤ r → r ≤ 4 * (2:ℝ)^z → z ∈ L := by
  by_cases pos : 0 < r
  · obtain ⟨a,lo,hi⟩ := exists_mem_Ico_zpow pos (show (1:ℝ) < 2 by norm_num)
    refine ⟨Icc (a-2) (a+1),by rw [Int.card_Icc]; omega,?_⟩
    intro z small large
    apply mem_Icc.mpr
    constructor
    · by_contra! early
      have h := zpow_lt_zpow_right₀ (show (1:ℝ) < 2 by norm_num)
        (show z + 2 < a by omega)
      rw [zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)] at h
      norm_num at h
      linarith only [h,lo,large]
    · by_contra! late
      have h := zpow_le_zpow_right₀ (show (1:ℝ) ≤ 2 by norm_num)
        (show (a + 1) + 1 ≤ z by omega)
      rw [zpow_add₀ (by norm_num : (2:ℝ) ≠ 0) (a + 1),zpow_one] at h
      linarith only [h,hi,small]
  · refine ⟨∅,by simp,fun z small _ => ?_⟩
    exact (pos (lt_of_lt_of_le (by positivity) small)).elim

namespace Decomposition
variable (T : Decomposition G n)

/-- The exact finite list of active dyadic scales at one bag can be
reserved within the budget `q_P`, independently of the set of lengths. -/
theorem active_scales [Finite V] (P : Pieces T k) (geo : Geodesic G d)
    (i : Fin (n+1)) :
    ∃ L : Finset ℤ, L.card ≤ 4 * k.choose 2 ∧
      ∀ z : ℤ, z ∈ L ↔ Active d (T.input i) (2^z) := by
  classical
  let _ : LinearOrder V := linearOrderOfSTO WellOrderingRel
  let A := (T.input i).toFinite.toFinset
  let pairs := (A ×ˢ A).filter fun pq => pq.1 < pq.2
  choose F size contains using four_scales
  let all := pairs.biUnion fun pq => F (d pq.1 pq.2)
  have bound : all.card ≤ 4 * k.choose 2 := by
    have small : A.card ≤ k := by
      rw [show A.card = (T.input i).ncard from (Set.ncard_eq_toFinset_card _).symm]
      exact P.small i
    apply (card_biUnion_le_card_mul pairs (fun pq => F (d pq.1 pq.2)) 4
      (fun _ _ => size _)).trans
    rw [show pairs.card = A.card.choose 2 from card_product_filter_lt,mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.choose_le_choose 2 small)
  refine ⟨all.filter fun z => Active d (T.input i) (2^z),
    (card_filter_le ..).trans bound,fun z => ?_⟩
  rw [mem_filter,and_iff_right_iff_imp]
  rintro ⟨x,hx,y,hy,lo,hi⟩
  have ax : x ∈ A := Set.Finite.mem_toFinset _ |>.mpr hx
  have ay : y ∈ A := Set.Finite.mem_toFinset _ |>.mpr hy
  have ne : x ≠ y := by
    rintro rfl
    rw [geo.diag] at lo
    exact (not_lt_of_ge lo) (by positivity)
  apply mem_biUnion.mpr
  rcases lt_or_gt_of_ne ne with h | h
  · exact ⟨(x,y),mem_filter.mpr ⟨mem_product.mpr ⟨ax,ay⟩,h⟩,contains _ _ lo hi⟩
  · rw [geo.sym x y] at lo hi
    exact ⟨(y,x),mem_filter.mpr ⟨mem_product.mpr ⟨ay,ax⟩,h⟩,contains _ _ lo hi⟩

/-- Start of an active run reaching `i`. Invoked only when the input at
`i` is active. Each child continuing the run inherits the same start. -/
def runStart (d : V → V → ℝ) (s : ℝ) (i : Fin (n+1)) : Fin (n+1) := by
  classical
  exact if hi : i = 0 then 0 else
    if Active d (T.input (T.parent i)) s then runStart d s (T.parent i) else i
termination_by i.val
decreasing_by exact T.earlier i hi

/-- The start is a nonroot bag where the current scale is active but
the parent's input is inactive. -/
theorem runStart_spec {s : ℝ} {i : Fin (n+1)} (onScale : Active d (T.input i) s) :
    let j := T.runStart d s i
    j ≠ 0 ∧ Active d (T.input j) s ∧ ¬ Active d (T.input (T.parent j)) s := by
  classical
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have ne : i ≠ 0 := by
      rintro rfl
      simp [Active,input] at onScale
    rw [runStart,dite_eq_right ne]
    split
    · exact ih _ (T.earlier i ne) (by assumption)
    · exact ⟨ne,onScale,by assumption⟩

/-- A continuing scale inherits the parent's launch without changing
its initial station. -/
theorem runStart_parent {s : ℝ} {i : Fin (n+1)} (hi : i ≠ 0)
    (h : Active d (T.input (T.parent i)) s) :
    T.runStart d s i = T.runStart d s (T.parent i) := by
  classical
  rw [runStart,dite_eq_right hi,ite_eq_left h]

/-- Direct lower estimate at pairs a definite distance from the current
input. The empty input of the root satisfies both `Away` conditions. -/
def Direct (d D : V → V → ℝ) (γ : ℝ) : Prop :=
  ∀ i, ∀ x ∈ T.bag i, ∀ y ∈ T.bag i, 0 < d x y →
    (Away d (T.input i) x (d x y / 16) ∨ Away d (T.input i) y (d x y / 16)) →
      γ * d x y ≤ D x y

/-- Lower estimate from the pair frozen at the start of an active run.
The reference set is the input of that start, which need not coincide
with the input of the current bag. -/
def Frozen (d D : V → V → ℝ) (ε ω : ℝ) : Prop :=
  ∀ i (z : ℤ), Active d (T.input i) (2^z) →
    ∀ x ∈ T.bag i, ∀ y ∈ T.bag i, 2^z ≤ d x y → d x y < 2 * (2^z) →
    let S := T.input (T.runStart d (2^z) i)
    (Away d S x (ε * 2^z) ∨ Away d S y (ε * 2^z)) → ω * d x y ≤ D x y

/-- The two bounds of §7 imply `lem:common` with its maximum and stated
constants. Only the first pseudometric is used for moving endpoints.
Neither this movement nor its loss is repeated along the active run. -/
theorem common_pair (geo : Geodesic G d) {D₀ D₁ : V → V → ℝ} {γ U ε ω : ℝ}
    (hγ : 0 ≤ γ) (hU : 0 < U) (tiny : ε ≤ 1/8) (margin : ε ≤ γ / (8*U))
    (nonneg : ∀ x y, 0 ≤ D₀ x y)
    (tri : ∀ x y z, D₀ x z ≤ D₀ x y + D₀ y z)
    (upper : ∀ x y, D₀ x y ≤ U * d x y)
    (direct : T.Direct d D₀ γ) (frozen : T.Frozen d D₁ ε ω)
    (i : Fin (n+1)) (x : V) (hx : x ∈ T.bag i) (y : V) (hy : y ∈ T.bag i) :
    min (γ/4) ω * d x y ≤ max (D₀ x y) (D₁ x y) := by
  by_cases eq : x = y
  · rw [eq,geo.diag,mul_zero]
    exact le_max_of_le_left (nonneg y y)
  have pos := geo.pos eq
  obtain ⟨z,lo,hi⟩ := exists_mem_Ico_zpow pos (show (1:ℝ) < 2 by norm_num)
  let s := (2:ℝ)^z
  have hs : 0 < s := zpow_pos (by norm_num : (0:ℝ) < 2) z
  change s ≤ d x y at lo
  have high : d x y < 2*s := by
    simpa only [zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),zpow_one,s,mul_comm] using hi
  have byFirst := mul_le_mul_of_nonneg_right (min_le_left (γ/4) ω) pos.le
  by_cases onScale : Active d (T.input i) s
  · let j := T.runStart d s i
    let S := T.input j
    by_cases far : Away d S x (ε*s) ∨ Away d S y (ε*s)
    · exact le_max_of_le_right ((mul_le_mul_of_nonneg_right (min_le_right ..)
        pos.le).trans (frozen i z onScale x hx y hy lo high far))
    -- Move to two representatives on the launching input. Both occur
    -- together in the parent, where this scale was inactive.
    unfold Away at far
    push Not at far
    obtain ⟨⟨u,hu,xu⟩,⟨v,hv,yv⟩⟩ := far
    obtain ⟨ne,_,off⟩ := T.runStart_spec onScale
    have parent : S ⊆ T.bag (T.parent j) := by
      change j ≠ 0 at ne
      simp only [S,input,ne,↓reduceIte]
      exact Set.inter_subset_right
    have fee := mul_le_mul_of_nonneg_right tiny hs.le
    have low' : 3*s/4 ≤ d u v := by
      linarith only [geo.tri x u v,geo.tri x v y,geo.sym y v,xu,yv,fee,lo]
    have high' : d u v ≤ 9*s/4 := by
      linarith only [geo.tri u x y,geo.tri u y v,geo.sym u x,xu,yv,fee,high]
    have far' := inactive geo (T.input (T.parent j)) s u v off low' high'
    have pay := direct (T.parent j) u (parent hu) v (parent hv)
      (by linarith only [hs,low']) far'
    -- Pay for each movement once using the global upper estimate.
    have travel : D₀ u v ≤ U * d x u + D₀ x y + U * d y v := by
      have left : D₀ u x ≤ U * d x u := by rw [geo.sym x u]; exact upper u x
      exact (tri u y v).trans (add_le_add
        ((tri u x y).trans (add_le_add left le_rfl)) (upper y v))
    have budget := (le_div_iff₀ (show 0 < 8*U by positivity)).mp margin
    apply le_max_of_le_left
    apply byFirst.trans
    linarith only [pay,travel,mul_le_mul_of_nonneg_left low' hγ,
      mul_le_mul_of_nonneg_left high.le hγ,mul_le_mul_of_nonneg_right budget hs.le,
      mul_le_mul_of_nonneg_left xu.le hU.le,mul_le_mul_of_nonneg_left yv.le hU.le]
  · have far := inactive geo (T.input i) s x y onScale
      (by linarith only [lo,hs]) (by linarith only [high,hs])
    apply le_max_of_le_left
    apply byFirst.trans
    linarith only [direct i x hx y hy pos far,mul_nonneg hγ pos.le]

/-- Form directly applicable to the two cut laws in §7. -/
theorem common_cost (geo : Geodesic G d) {R P : Law V} {γ ε ω : ℝ}
    (hγ : 0 ≤ γ) (tiny : ε ≤ 1/8) (margin : ε ≤ γ/8)
    (upper : ∀ x y, R.cost x y ≤ d x y)
    (direct : T.Direct d R.cost γ) (frozen : T.Frozen d P.cost ε ω)
    (i : Fin (n+1)) (x : V) (hx : x ∈ T.bag i) (y : V) (hy : y ∈ T.bag i) :
    min (γ/4) ω * d x y ≤ (R.plus P).cost x y := by
  have bound := T.common_pair geo hγ (U := 1) zero_lt_one tiny (by simpa using margin)
    R.nonneg R.triangle (by simpa using upper) direct frozen i x hx y hy
  rw [Law.plus_cost]
  exact bound.trans (max_le (le_add_of_nonneg_right (P.nonneg x y))
    (le_add_of_nonneg_left (R.nonneg x y)))

#print axioms geodesic_distance
#print axioms active_scales
#print axioms runStart
#print axioms runStart_spec
#print axioms runStart_parent
#print axioms common_pair
#print axioms common_cost

end Decomposition
end GNRS.Assembly
