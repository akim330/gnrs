import Proofs.Combinatorics.GNRSAssemblyScheduleSamples
import Proofs.Combinatorics.GNRSAssemblyPartitions

/-!
# The separator law on the entire tree of pieces

Construct the two tests of Lemma `lem:retire` in §8 of
`Papers/gnrs-article.tex` for one averaged law on the final graph.
The first test takes the launch station itself as the comparison
station. The second uses one padded part at a scale determined by
the endpoint's distance from the launch. Both comparisons read an
actual frozen slot of the same prepared tree.
-/

noncomputable section
namespace GNRS.Assembly.Schedule
open SimpleGraph Problem Metric Finset

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {n k : ℕ} {T : Decomposition G n}
  {l : V → V → ℝ} {h : V → ℝ} {o : V} {α π : ℝ}

namespace Parameters
variable (B : Parameters (max 1 k) α π)

/-- All comparisons are against the same joint law. For the first test
use the full set of partition draws. For the second restrict to one
event of mass at least `π` before examining any grid vector. -/
theorem on_routes {Ω : Type} [Fintype Ω] (D : Plan T B.m h o)
    (P : Pieces T k) (gc : G.Connected) (hl : Lengths G l) (ho : o ∈ T.bag 0)
    (J : Finset ℤ) (w : Ω → ℝ) (one : ∑ e, w e = 1) (label : Ω → ℤ → V → V)
    (E : Law V) (Δ : ℝ) (fit : Fits (distance G l) h E)
    (diam : ∀ x y, distance G l x y ≤ Δ)
    (cover : let _ := hl.metric gc
             ∀ b x, 0 < height T o b x →
               ∃ z : J, 2^z.val ≤ height T o b x ∧ height T o b x < 2 * 2^z.val)
    (parts : ∀ e z, z ∈ J → ∀ x y, label e z x = label e z y →
      distance G l x y ≤ B.η * 2^z)
    (pad : ∀ z ∈ J, ∀ x, ∃ good : Finset Ω, π ≤ ∑ e ∈ good, w e ∧
      ∀ e ∈ good, ∀ y, distance G l x y ≤ α * (B.η * 2^z) → label e z y = label e z x)
    (sample : B.Testable D P gc hl ho J w label E Δ) :
    B.rates.OnRoutes P gc hl E ho := by
  let _ := hl.metric gc
  intro i j x hx y hy s sep _ outside
  let C := T.chain i
  let A := C.route P gc hl hx ho
  have bounded (t : ℕ) (ht : t ≤ C.depth + 1) (z : V) : A.d z t ≤ Δ := by
    obtain ⟨p,hp⟩ := A.nonempty t ht
    exact (infDist_le_dist_of_mem (show p ∈ (A.P t : Set V) from hp)).trans (diam z p)
  have launch (a : ℕ) (ha : a ≤ C.depth) (v : V) :
      A.d v a = height T o (C.node a) v := by
    rw [Route.d,C.route_launch P gc hl hx ho ha]
    rfl
  rw [show B.rates.K = B.K from B.parameter.symm]
  apply A.tests_of_samples B.hk B.count B.list_pos (lt_min B.hp zero_lt_one)
    B.slope_pos B.parameter B.gap_ge fit.upper
  · intro a sa u au ur un z hz pos
    -- A positive launch distance excludes an immediate test at the
    -- terminal singleton. Its observed bit still may be at that leaf.
    have ad : a ≤ C.depth := by
      by_contra! late
      have eq : a = u := by omega
      subst u
      exact pos.ne' (infDist_zero_of_mem (show z ∈ (A.P a : Set V) from hz))
    apply sample i j x hx y hy s a a u sep sa le_rfl ad au un ur outside
      z hz z _ _ univ (B.launch_margin pos.le (bounded a (au.trans un) z)) one.ge
    intro e _ g q hq
    have qin : q ∈ T.launchSet o (C.node a) := by
      rw [← C.route_launch P gc hl hx ho ad]
      exact hq
    rw [launch a ad z]
    exact D.steep_launch (label e) B.η B.list_pos B.hk g _ z q qin
  · intro a t st tn live pos test z hz _
    -- Determine one scale and one event before considering any of the
    -- station vertices. Its grid coordinate may differ by comparison.
    obtain ⟨atime,tr⟩ := (A.mem_live tn).mp live
    have td : t ≤ C.depth := by
      by_contra! late
      have eq : t = C.depth + 1 := by omega
      have hx' : x ∈ A.P t := by rw [eq]; exact C.route_leaf P gc hl hx ho
      exact pos.ne' (infDist_zero_of_mem (show x ∈ (A.P t : Set V) from hx'))
    have mon : A.d x t ≤ A.d x a :=
      A.nested _ le_rfl x (C.route_leaf P gc hl hx ho) a t atime tn
    have step := launch a (atime.trans td)
    have own := mon.trans_eq (step x)
    obtain ⟨scale,lo,hi⟩ := cover _ _ (pos.trans_le own)
    obtain ⟨good,mass,padded⟩ := pad scale.val scale.property x
    have endTime := A.retire_le B.K (atime.trans tn)
    apply sample i j x hx y hy s a t _ sep st atime td tr endTime le_rfl outside
      z hz x _ _ good (B.gap_margin pos.le (bounded t tn x))
      ((min_le_left π 1).trans mass)
    intro e he g q hq
    have hit := C.route_hit P gc hl hx ho atime tn
    have dich := A.dichotomy B.threshold pos mon hit test hq
    rw [step x,step q,← B.radius] at dich
    exact D.steep_gap (label e) B.ha B.small B.eta_pos B.eta_le B.list_pos B.hk
      g _ x q pos own dich scale lo hi (parts e _ scale.property) (padded e he)

/-- Produce the separator law from the graph, tree, contraction and
padding. The root vertex may be chosen arbitrarily in the root bag.
No statement about height on the cores is used for this law. -/
theorem separator (P : Pieces T k) (gc : G.Connected) (hl : Lengths G l)
    (ho : o ∈ T.bag 0) (pad : Padding (distance G l) α π)
    (hh : ∀ x y, |h x - h y| ≤ distance G l x y) :
    ∃ E : Law V, Fits (distance G l) h E ∧ B.rates.OnRoutes P gc hl E ho := by
  let _ := hl.metric gc
  obtain ⟨D,agree⟩ := Plan.exists_plan P gc hl ho B.K h B.many
  obtain ⟨J,cover⟩ := scales T o
  obtain ⟨Ω,fin,w,label,pos,one,parts,padded⟩ := partitions pad J B.eta_pos
  obtain ⟨E,Δ,fit,diam,samples⟩ := B.sample D P gc hl ho hh agree J w pos one label
  exact ⟨E,fit,B.on_routes D P gc hl ho J w one label E Δ fit diam cover parts padded samples⟩

#print axioms on_routes
#print axioms separator
end Parameters

/-- The separator estimate of §8, uniform in depth, bag size and graph
size. The loss depends only on the adhesion and padding constants. -/
theorem separator_law (k : ℕ) {α π : ℝ} (ha : 0 < α) (ha' : α ≤ 1/8) (hp : 0 < π) :
    ∃ C : ℝ, 1 ≤ C ∧
    ∀ (W : Type*) [Fintype W] (F : SimpleGraph W) (_ : F.Connected)
      (n : ℕ) (T : Decomposition F n) (_ : Pieces T k)
      (l : W → W → ℝ), Lengths F l → Padding (distance F l) α π →
      ∀ h : W → ℝ, (∀ x y, |h x - h y| ≤ distance F l x y) →
        ∃ E : Law W, Fits (distance F l) h E ∧ T.Separates (distance F l) E C := by
  let B := Parameters.choose (k := max 1 k) (by omega) ha ha' hp
  refine ⟨B.rates.loss k,B.rates.loss_ge k,?_⟩
  intro W _ F gc n T P l hl pad h hh
  obtain ⟨o,ho⟩ := P.bag_nonempty gc 0
  obtain ⟨E,fit,tests⟩ := B.separator P gc hl ho pad hh
  exact ⟨E,fit,B.rates.separates P gc hl tests⟩

#print axioms separator_law
end GNRS.Assembly.Schedule
