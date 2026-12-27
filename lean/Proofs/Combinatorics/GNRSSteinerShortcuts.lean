import Proofs.Combinatorics.GNRSSteinerGuardedWalk

/-!
# Routing through the buffered groups

The induction counts only bag entries of rank below a current ceiling.
On an unmarked gap that ceiling is lowered to the oldest rank of the
parent walk. This removes an entry at every point of the gap by the
guard property. Counting the full bag size again on the gap would not
give the required strict decrease.
-/

noncomputable section
open scoped Classical
namespace GNRS.Steiner
open SimpleGraph Problem Finset

variable {V : Type*} {G : SimpleGraph V} {l : V → V → ℝ}
  {s : Stage V} {a d : ℝ} {h : ℕ} {x y : V}

/-- At each level we pay for boundedly many marked clusters and
one more gap than the number of marked clusters. -/
def budget (h : ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => budget h n + packing h * (budget h n + 5)

/-- Lowering the ceiling to a mandatory entry removes at least that
entry from the usable part of a bag. -/
theorem usable_lt {B : Finset ℕ} {i j : ℕ} (hi : i ∈ B) (lt : i < j) :
    (B.filter (· < i)).card < (B.filter (· < j)).card := by
  apply card_lt_card
  refine ⟨?_, ?_⟩
  · intro k hk
    obtain ⟨mem, a⟩ := mem_filter.mp hk
    exact mem_filter.mpr ⟨mem, a.trans lt⟩
  · exact fun sub => (mem_filter.mp (sub (mem_filter.mpr ⟨hi, lt⟩))).2.false

namespace Full
variable (F : Full G l h d s)
include F

/-- Uniform route bound under a variable ceiling. The ceiling
contains every rank of the walk strictly below it. -/
theorem shortcut (hl : Lengths G l) (hd : 0 < d) (le : d ≤ a) (diam : 2 * radius h d ≤ a)
    (p : G.Walk x y) (lp : Signed.cost l p ≤ d) (n k : ℕ)
    (bound : ∀ z ∈ p.support, s.rank z < k ∧ ((s.bag z).filter (· < k)).card ≤ n) :
    Route G l s.center a (budget h n) x y := by
  induction n generalizing x y k with
  | zero =>
    obtain ⟨lt, cnt⟩ := bound _ p.start_mem_support
    have own : s.rank x ∈ s.bag x := F.guard _ (F.positive x) _ _ .nil
      (inside_nil G (Nat.le_refl (s.rank x))) hd.le (.inl rfl)
    have h := usable_lt own lt
    omega
  | succ n ih =>
    obtain ⟨v, hv, high⟩ := exists_max_image p.support.toFinset s.rank
      ⟨x, List.mem_toFinset.mpr p.start_mem_support⟩
    have mem := List.mem_toFinset.mp hv
    have hp : Inside (s.below (s.rank v)) p :=
      fun z hz => high z (List.mem_toFinset.mpr hz)
    obtain ⟨I, cnt, cover⟩ := F.cover hl hp lp mem
    let A := {z | s.rank z = s.rank v}
    let Z := {z | z ∈ p.support}
    have gap (u w) (q : G.Walk u w) (inside : Inside Z q)
        (lq : Signed.cost l q ≤ d) (avoid : Inside Aᶜ q) :
        Route G l s.center a (budget h n) u w := by
      apply ih q lq (s.rank v)
      intro z hz
      have z' : z ∈ p.support := inside _ hz
      have lt := lt_of_le_of_ne (high z (List.mem_toFinset.mpr z')) (avoid _ hz)
      have step := usable_lt (F.mandatory hl hp lp mem z') (bound v mem).1
      exact ⟨lt, Nat.le_of_lt_succ (step.trans_le (bound _ z').2)⟩
    have ha := hd.trans_le le
    have hroute := Route.charge hl ha le (fun _ _ e => F.same_route hl diam e)
      gap p (fun _ e => e) lp I cover
    exact hroute.mono ha (Nat.add_le_add_left (Nat.mul_le_mul_right _ cnt) _)

/-- Apply the variable-ceiling estimate to an arbitrary short walk. -/
theorem short_route (hl : Lengths G l) (hd : 0 < d) (le : d ≤ a)
    (diam : 2 * radius h d ≤ a) (p : G.Walk x y) (lp : Signed.cost l p ≤ d) :
    Route G l s.center a (budget h h) x y := by
  apply F.shortcut hl hd le diam p lp h (p.support.toFinset.sup s.rank + 1)
  intro z hz
  exact ⟨Nat.lt_succ_of_le (le_sup (List.mem_toFinset.mpr hz)),
    (card_filter_le _ _).trans (F.width z)⟩

end Full

/-- Number of cluster names and length multiplier at target scale.
A route of length at most the target scale has at most `2*h+3`
maximal blocks at the smaller scale. -/
def scatteringCount (h : ℕ) : ℕ := (2 * (h + 1) + 1) * (budget h h + 2)

theorem count_pos (h : ℕ) : 1 ≤ scatteringCount h := by
  unfold scatteringCount
  exact Nat.mul_pos (by omega) (by omega)

/-- The full graph need not be connected. Both the strong diameter
and the replacement witnesses use actual walks at the input lengths. -/
theorem shortcuts [Fintype V] (hl : Lengths G l) (ha : 0 < a)
    (ex : ¬ Minor (⊤ : SimpleGraph (Fin h)) G) :
    ∃ c : V → V,
      (∀ x y, c x = c y → ∃ p : G.Walk x y,
        Inside {z | c z = c x} p ∧ Signed.cost l p ≤ a) ∧
      ∀ x y (p : G.Walk x y), Signed.cost l p ≤ a →
        Route G l c a (scatteringCount h) x y := by
  let d := a / (2 * ((h : ℝ) + 1))
  have hd : 0 < d := by unfold d; positivity
  have exactScale : 2 * ((h : ℝ) + 1) * d = a := mul_div_cancel₀ _ (by positivity)
  have le : d ≤ a := by linarith only [hd, exactScale, mul_nonneg (Nat.cast_nonneg h) hd.le]
  have diam : 2 * radius h d ≤ a := by unfold radius; linarith only [exactScale]
  obtain ⟨s, F⟩ := construct hl hd ex
  refine ⟨s.center, fun x y e => ?_, ?_⟩
  · obtain ⟨p, hp, lp⟩ := F.within hl e
    exact ⟨p, hp, lp.trans diam⟩
  intro x y p lp
  apply Route.blocks hl ha hd (fun _ _ q lq => F.short_route hl hd le diam q lq)
    p lp (2 * (h + 1))
  push_cast
  exact lp.trans_eq exactScale.symm

#print axioms usable_lt
#print axioms Full.shortcut
#print axioms Full.short_route
#print axioms count_pos
#print axioms shortcuts

end GNRS.Steiner
