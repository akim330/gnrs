import Proofs.Combinatorics.GNRSFullRefinement
import Proofs.Combinatorics.GNRSTightReduction

/-!
# The uniform lower factor for normalized tight graphs

Apply §§4–6 of `Papers/gnrs-article.tex` to every ordered pair of
distinct vertices at once. This file constructs all the inputs of
`Tests.combined` on an actual subdivision, except for the explicit
radial walk criterion `SuffixInput`. The resulting factor depends only
on the excluded clique order and the two constants in that criterion.
-/

noncomputable section
open scoped Classical
namespace GNRS.Changing
open SimpleGraph Trace Problem Assembly RecordBlocks Picked Finset

universe u
variable {V α : Type*} [Fintype V] {G : SimpleGraph V}
  {T : Tight G} {k : ℕ} {θ c : ℝ} {P : Parameters k θ} {o : V}

/-- Cover any normalized demand list by finitely many dyadic levels.
The list and hence the level set may be empty. -/
lemma levels_for (I : Finset α) (d : α → ℝ) (hd : ∀ i ∈ I, 1 ≤ d i) :
    ∃ L : Finset ℕ, ∀ i ∈ I, ∃ j ∈ L, scale j ≤ d i ∧ d i < 2 * scale j := by
  have pick (i : I) : ∃ j, scale j ≤ d i ∧ d i < 2 * scale j := by
    obtain ⟨j,lo,hi⟩ := exists_nat_pow_near (hd i i.property) (by norm_num : (1 : ℝ) < 2)
    rw [pow_succ, mul_comm] at hi
    exact ⟨j,lo,hi⟩
  choose j hj using pick
  exact ⟨univ.image j, fun i hi => ⟨_,mem_image_of_mem j (mem_univ ⟨i,hi⟩),hj ⟨i,hi⟩⟩⟩

/-- Perform descending selection for all demands. Several demands may
have the same center at one level. -/
theorem Stage.pick (B : Stage T P o) (I : Finset α) (x y : α → V)
    (hL : ∀ i ∈ I, ∃ j ∈ B.levels, scale j ≤ demand T.network x y i ∧
      demand T.network x y i < 2 * scale j) :
    ∃ A : Picked B.setup, A.toRates = B.rates ∧ ∀ i ∈ I, ∃ j ∈ B.setup.levels,
      (T.network.pt (x i), demand T.network x y i) ∈ A.demands j := by
  let d := demand T.network x y
  let J := fun j => {p : T.Point × ℝ | ∃ i ∈ I, scale j ≤ d i ∧ d i < 2 * scale j ∧
    T.network.pt (x i) = p.1 ∧ d i = p.2}
  have sized : B.setup.Sized J := by
    rintro j _ u r ⟨i,_,hl,hh,hu,hr⟩
    change T.network.pt (x i) = u at hu
    change d i = r at hr
    subst u r
    exact ⟨B.vertices _,hl,hh⟩
  obtain ⟨A,hA,hJ⟩ := choose_centers B.rates J sized
  refine ⟨A,hA,?_⟩
  intro i hi
  obtain ⟨j,hj,hl,hh⟩ := hL i hi
  exact ⟨j,hj,by rw [hJ]; exact ⟨i,hi,hl,hh,rfl,rfl⟩⟩

namespace Parameters
variable (P : Parameters k θ)

def lower (c : ℝ) :=
  bothFactor k (Calibration.a k) P.b P.H (4 * Shifts.bound P.cap) c

lemma lower_pos (hc : 0 < c) : 0 < P.lower c :=
  bothFactor_pos _ (Calibration.a_pos _) P.b_pos P.H_pos
    (mul_pos (by norm_num) (Shifts.bound_pos P.rate)) hc

/-- Start from a graph, a normalized list and the walk criterion on
subdivisions. Use no assumptions about samples or particular paths. -/
theorem law_on (hk : 4 ≤ k) (hc : 0 < c) (T : Tight G)
    (ex : ¬ Minor (⊤ : SimpleGraph (Fin k)) G)
    (rad : ∀ S : Finset T.Point, (∀ v, T.network.pt v ∈ S) →
      SuffixInput (T.subdivision S) (Calibration.a k / 16) θ c)
    (I : Finset α) (x y : α → V)
    (hd : ∀ i ∈ I, 1 ≤ demand T.network x y i) :
    ∃ L : Law V, (∀ v z, L.oneMass v - L.oneMass z = T.h v - T.h z) ∧
      (∀ v z, L.cost v z ≤ dist (T.network.pt v) (T.network.pt z)) ∧
      ∀ i ∈ I, P.lower c * demand T.network x y i ≤ L.cost (x i) (y i) := by
  obtain ⟨o⟩ := T.connected.nonempty
  obtain ⟨S,hS⟩ := levels_for I _ hd
  obtain ⟨B,hB,_⟩ := Stage.exists_uniform T P o hk ex S ∅
  rw [← hB] at hS
  obtain ⟨A,hA,hlist⟩ := B.pick I x y hS
  obtain ⟨M,_,hv,ready,budget⟩ := B.setup.full_refinement (o := o) rfl A I x y
  obtain ⟨tests⟩ := B.tests_ready A hA I x y hd hv ready hc (rad M hv)
  have hk' : 0 < 4 * Shifts.bound A.cap := mul_pos (by norm_num) (Shifts.bound_pos A.rate)
  obtain ⟨L,hm,hu,hl⟩ := tests.combined hc hk' budget hlist
  have hcap : A.cap = P.cap := congrArg Rates.cap hA
  rw [hcap] at hl
  exact ⟨L.pullback (old T hv),fun v z => hm _ _,fun v z => hu _ _,hl⟩

/-- Apply the preceding construction to the entire list of ordered
pairs with distinct endpoints. On the diagonal both distances vanish. -/
theorem normalized (hk : 4 ≤ k) (hc : 0 < c) :
    NormalizedHeight.{u} k (Calibration.a k / 16) θ c (P.lower c) := by
  intro W _ F T ex hd rad
  let I : Finset (W × W) := univ.filter (fun p => p.1 ≠ p.2)
  have he (v z : W) : distance F T.len v z = dist (T.network.pt v) (T.network.pt z) :=
    exact_dist T.network T.geodesic _ _
  have h : ∀ i ∈ I, 1 ≤ demand T.network Prod.fst Prod.snd i := by
    intro i hi
    exact (hd _ _ (mem_filter.mp hi).2).trans_eq (he _ _)
  obtain ⟨L,hm,hu,hl⟩ := P.law_on hk hc T ex rad I _ _ h
  refine ⟨L,hm,?_⟩
  intro v z
  rw [he]
  refine ⟨?_,hu v z⟩
  by_cases hz : v = z
  · subst z
    simp
  · exact hl (v,z) (mem_filter.mpr ⟨mem_univ _,hz⟩)

#print axioms levels_for
#print axioms Stage.pick
#print axioms lower_pos
#print axioms law_on
#print axioms normalized

end Parameters
end GNRS.Changing
