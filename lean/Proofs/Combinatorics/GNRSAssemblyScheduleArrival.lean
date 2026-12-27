import Proofs.Combinatorics.GNRSAssemblyScheduleRoute

/-!
# A single reservation schedule on every branch

The route in `GNRSAssemblyScheduleRoute` terminates at a specified
occurrence of a specified vertex. For the separator experiment in §8
the list of old reservations at an input must be fixed before either
is selected. Show that any two paths meeting at a bag have identical
prefixes through it. The prefix lemma for the deterministic schedule
then supplies one set of reservations per bag, simultaneously.
-/

noncomputable section
namespace GNRS.Assembly.Decomposition
open SimpleGraph Problem Metric Schedule

variable {V : Type*} {G : SimpleGraph V} {n k : ℕ} {T : Decomposition G n}
  {i j : Fin (n+1)} {o x : V} {l : V → V → ℝ}

/-- Include the permanent singleton launch at the original root.
All other stations are the incoming adhesions. -/
def launchSet (T : Decomposition G n) (o : V) (b : Fin (n+1)) : Set V :=
  if b = 0 then {o} else T.input b

lemma launch_small (P : Pieces T k) (o : V) (b : Fin (n+1)) :
    (T.launchSet o b).ncard ≤ max 1 k := by
  unfold launchSet
  split
  · simp
  · exact (P.small _).trans (le_max_right ..)

lemma launch_nonempty (P : Pieces T k) (o : V) (b : Fin (n+1)) :
    (T.launchSet o b).Nonempty := by
  unfold launchSet
  split
  · exact ⟨o,rfl⟩
  · exact P.meets _ (by assumption)

namespace Chain
variable (C : Chain T i)

/-- The unique parent determines the entire prefix, including its length.
The indices after the tip need not agree. -/
theorem align (D : Chain T j) {u v : ℕ} (hu : u ≤ C.depth) (hv : v ≤ D.depth)
    (meet : C.node u = D.node v) :
    u = v ∧ ∀ a ≤ u, C.node a = D.node a := by
  induction u generalizing v with
  | zero =>
    rw [C.root] at meet
    have eq : v = 0 := by
      by_contra h
      exact D.nonroot (Nat.pos_of_ne_zero h) hv meet.symm
    exact ⟨eq.symm,fun a ha => by rw [Nat.eq_zero_of_le_zero ha,C.root,D.root]⟩
  | succ u ih =>
    cases v with
    | zero =>
      rw [D.root] at meet
      exact (C.nonroot (Nat.succ_pos _) hu meet).elim
    | succ v =>
      have parent := (C.step u hu).2.symm.trans
        ((congrArg T.parent meet).trans (D.step v hv).2)
      obtain ⟨rfl,prev⟩ := ih (by omega) (by omega) parent
      refine ⟨rfl,fun a ha => ?_⟩
      rcases ha.eq_or_lt with eq | earlier
      · rwa [eq]
      · exact prev a (Nat.le_of_lt_succ earlier)

/-- The slot recorded for a launch is indexed by the depth of its bag.
This depth is independent of the descendant through which it is read. -/
theorem depth_node {t : ℕ} (ht : t ≤ C.depth) :
    (T.chain (C.node t)).depth = t :=
  (C.align (T.chain (C.node t)) ht le_rfl (T.chain _).tip.symm).1.symm

variable [Fintype V] (P : Pieces T k) (gc : G.Connected) (hl : Lengths G l)
  (hx : x ∈ T.bag i) (ho : o ∈ T.bag 0)

/-- Identify the station even for the permanent reservation. -/
theorem route_launch {s : ℕ} (hd : s ≤ C.depth) :
    let _ := hl.metric gc
    ((C.route P gc hl hx ho).P s : Set V) = T.launchSet o (C.node s) := by
  let _ := hl.metric gc
  dsimp only
  rcases Nat.eq_zero_or_pos s with eq | pos
  · subst s
    rw [C.route_root P gc hl hx ho,C.root]
    simp [launchSet]
  · rw [C.route_station P gc hl hx ho pos hd,launchSet,ite_eq_right (C.nonroot pos hd)]

/-- When a reservation retires at the leaf, the bit of that leaf is
read from the last original bag. Earlier stations use the child bag
of their own incoming adhesion. -/
theorem route_member {u : ℕ} (hu : u ≤ C.depth+1) {z : V} :
    let _ := hl.metric gc
    z ∈ (C.route P gc hl hx ho).P u → z ∈ T.bag (C.node (min u C.depth)) := by
  let _ := hl.metric gc
  dsimp only
  intro hz
  rcases hu.eq_or_lt with eq | lt
  · subst u
    change z ∈ (C.station x o (C.depth+1)).toFinite.toFinset at hz
    simp [station] at hz
    rw [min_eq_right (Nat.le_succ _),C.tip,hz]
    exact hx
  · have hd := Nat.le_of_lt_succ lt
    rw [min_eq_left hd]
    change z ∈ ((C.route P gc hl hx ho).P u : Set V) at hz
    rw [C.route_launch P gc hl hx ho hd,launchSet] at hz
    split at hz
    · rename_i root
      rw [root,show z = o from hz]
      exact ho
    · exact ((input_iff (by assumption)).mp hz).1

end Chain

variable [Fintype V]

/-- One schedule for all routes, with the same capacity on every
incoming branch. It depends only on the tree, metric, root vertex and
parameter `K`. In particular it is independent of all fresh noise. -/
theorem arrivals (P : Pieces T k) (gc : G.Connected) (hl : Lengths G l)
    (ho : o ∈ T.bag 0) (K : ℝ) :
    let _ := hl.metric gc
    ∃ old : Fin (n+1) → Finset ℕ,
      (∀ b, (old b).card ≤ capacity (max 1 k)) ∧
      ∀ i, ∀ x, ∀ hx : x ∈ T.bag i, ∀ t ≤ (T.chain i).depth,
        old ((T.chain i).node t) = ((T.chain i).route P gc hl hx ho).old K t := by
  let _ := hl.metric gc
  choose v hv using P.bag_nonempty gc
  let Q (b : Fin (n+1)) := (T.chain b).route P gc hl (hv b) ho
  refine ⟨fun b => (Q b).old K (T.chain b).depth,
    fun b => (Q b).old_card K _ (Nat.le_succ _),?_⟩
  intro i x hx t ht
  let C := T.chain i
  let b := C.node t
  let D := T.chain b
  obtain ⟨eq,same⟩ := C.align D ht le_rfl D.tip.symm
  change (Q b).old K D.depth = (C.route P gc hl hx ho).old K t
  refine (congrArg ((Q b).old K) eq.symm).trans ?_
  apply Route.old_congr K (eq.le.trans (Nat.le_succ _))
  intro a ha
  apply Finset.coe_injective
  change ((D.route P gc hl (hv b) ho).P a : Set V) = _
  rw [D.route_launch P gc hl (hv b) ho (by omega),C.route_launch P gc hl hx ho
    (ha.le.trans ht),same a ha.le]

#print axioms launch_small
#print axioms launch_nonempty
#print axioms Chain.align
#print axioms Chain.depth_node
#print axioms Chain.route_launch
#print axioms Chain.route_member
#print axioms arrivals
end GNRS.Assembly.Decomposition
