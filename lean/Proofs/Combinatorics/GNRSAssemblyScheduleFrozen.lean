import Proofs.Combinatorics.GNRSAssemblyScheduleSlots

/-!
# Tracking a selected pair through its retirement

Section 8 of `Papers/gnrs-article.tex`. On a branch, the table leaving
station `t` records every pair chosen through time `t`. If launch `a`
is still alive, its slots are excluded from every later update up to
and including retirement. Thus the frozen threshold estimate can be
read at the original scalar, including its value beyond retirement.
-/

noncomputable section
namespace GNRS.Assembly.Schedule.Plan
open SimpleGraph Problem Slots Relation

variable {V : Type*} {m n k : ℕ} {G : SimpleGraph V} {T : Decomposition G n}
  {i j : Fin (n+1)} {h : V → ℝ} {o : V} {M : ℝ}
  (D : Plan T m h o) (v : Fin (n+1) → V → ℝ) (C : T.Chain i)

/-- Copying the state at a branch preserves every former assignment of
slots to launch times, even assignments that are no longer needed. -/
theorem recorded {a t : ℕ} (atime : a ≤ t) (td : t ≤ C.depth) :
    (D.outgoing v (C.node t)).atTime a = D.chosen v (C.node a) := by
  induction t with
  | zero =>
    have eq : a = 0 := by omega
    rw [eq,outgoing,State.put,C.depth_node td]
    simp
  | succ t ih =>
    rcases atime.eq_or_lt with eq | lt
    · rw [eq,outgoing,State.put,C.depth_node td]
      simp
    · have step := C.step t td
      rw [outgoing,State.put,C.depth_node td]
      change Function.update _ _ _ a = _
      rw [Function.update_of_ne lt.ne,D.parent v step.1,step.2]
      exact ih (by omega) (by omega)

/-- Both slots from a still-reserved launch are outside the selected
pair at every strictly later station. -/
theorem untouched {a t : ℕ} (lt : a < t) (td : t ≤ C.depth)
    (survives : a ∈ D.old (C.node t)) :
    ∀ p ∈ pairSet (D.chosen v (C.node a)), p ∉ D.changed v (C.node t) := by
  cases t with
  | zero => omega
  | succ t =>
    have step := C.step t td
    have kept := (D.good (C.node (t+1)) (D.incoming v (C.node (t+1)))).2.1 a survives
    have eq : (D.incoming v (C.node (t+1))).atTime a = D.chosen v (C.node a) := by
      rw [D.parent v step.1,step.2,D.recorded v C (by omega) (by omega)]
    rw [eq] at kept
    exact kept

/-- The level is preserved as a function on the entire host. In
particular we can evaluate the frozen scalar at a later leaf which
need not occur anywhere during the reservation. -/
theorem frozen {a t : ℕ} (atime : a ≤ t) (td : t ≤ C.depth)
    (survives : ∀ b, a < b → b ≤ t → a ∈ D.old (C.node b)) :
    plus h (D.table v (C.node t)) (D.chosen v (C.node a)).1 = D.level v (C.node a) := by
  induction t with
  | zero =>
    have eq : a = 0 := by omega
    rw [eq]
    rfl
  | succ t ih =>
    rcases atime.eq_or_lt with eq | lt
    · rw [eq]
      rfl
    · have step := C.step t td
      have keep := D.untouched v C lt td (survives _ lt le_rfl)
        (D.chosen v (C.node a)).1 (Finset.mem_insert_self ..)
      have eq : D.table v (C.node (t+1)) (D.chosen v (C.node a)).1 =
          D.table v (C.node t) (D.chosen v (C.node a)).1 := by
        rw [table,outgoing,State.off _ _ _ _ _ keep,D.parent v step.1,step.2]
        rfl
      have prev := ih (by omega) (by omega)
        (fun b lo hi => survives b lo (hi.trans (Nat.le_succ _)))
      rw [plus,eq]
      exact prev

variable [Fintype V] {l : V → V → ℝ} {K : ℝ} {x y z : V} {L : Law V}

/-- Apply the branch estimate at any test station below the separator.
The launch can predate the separator, and the reservation may retire
immediately at the test. The singleton leaf requires no extra update. -/
theorem refresh (carry : Carries T M h (D.table v) (D.changed v) L)
    (P : Pieces T k) (gc : G.Connected) (hl : Lengths G l)
    (hx : x ∈ T.bag i) (ho : o ∈ T.bag 0) (hy : y ∈ T.bag j)
    {s a t u : ℕ} (sep : 0 < s) (st : s ≤ t) (atime : a ≤ t)
    (td : t ≤ (T.chain i).depth) (tu : t ≤ u) (un : u ≤ (T.chain i).depth+1)
    (outside : ¬ T.Below j ((T.chain i).node s)) :
    let _ := hl.metric gc
    let A := (T.chain i).route P gc hl hx ho
    (∀ b ≤ (T.chain i).depth, D.old ((T.chain i).node b) = A.old K b) →
    u ≤ A.retire K a → z ∈ A.P u →
    let f := D.level v ((T.chain i).node a)
    ∃ b ∈ insert (-M) (insert M ((A.P t).image f)), |f z - b| ≤ 2 * m * L.cost y z := by
  let _ := hl.metric gc
  let C := T.chain i
  let A := C.route P gc hl hx ho
  dsimp only
  intro agree untilRetire hz
  have pos := sep.trans_le st
  have beyond : ¬ T.Below j (C.node t) :=
    fun hj => outside (ReflTransGen.trans hj (C.below st td))
  have alive (b : ℕ) (lo : a < b) (hi : b ≤ u) (bd : b ≤ C.depth) :
      a ∈ D.old (C.node b) := by
    rw [agree b bd,A.mem_old (hi.trans un)]
    exact ⟨lo,hi.trans untilRetire⟩
  have fixed := D.frozen v C atime td (fun b lo hi =>
    alive b lo (hi.trans tu) (hi.trans td))
  have keep (b : ℕ) (lo : t < b) (hi : b ≤ u) (bd : b ≤ C.depth) :=
    D.untouched v C (atime.trans_lt lo) bd (alive b (atime.trans_lt lo) hi bd)
      (D.chosen v (C.node a)).1 (Finset.mem_insert_self ..)
  have result := carry i j t u pos tu td un beyond y hy z
    (C.route_member P gc hl hx ho un hz) _ keep
  have station : (T.input (C.node t)).toFinite.toFinset = A.P t := by
    apply Finset.coe_injective
    rw [Set.Finite.coe_toFinset,C.route_station P gc hl hx ho pos td]
  change plus h (D.table v ((T.chain i).node t)) (D.chosen v ((T.chain i).node a)).1 = _
    at fixed
  dsimp only at result
  rw [fixed,station] at result
  exact result

#print axioms recorded
#print axioms untouched
#print axioms frozen
#print axioms refresh
end GNRS.Assembly.Schedule.Plan
