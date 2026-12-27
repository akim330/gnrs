import Proofs.Combinatorics.GNRSAssemblyScheduleArrival
import Proofs.Combinatorics.GNRSAssemblyRefreshData
import Proofs.Combinatorics.GNRSAssemblyTemporary

/-!
# Preparing the separator slots before the threshold draw

The reserve operation for §8 needs the identities of the two chosen slots,
their old mean *everywhere* on the host, and the time of each launch on
the path. Keeping only the new difference would lose the information that
its first slot has a known slope when the fresh grid variable changes.
The chosen pair below depends on the incoming table and station only.
-/

noncomputable section
namespace GNRS.Assembly.Schedule
open Finset SimpleGraph Relation Slots

variable {V : Type*} {m n k : ℕ} {G : SimpleGraph V} {T : Decomposition G n}
  {X : Set V} {h u : V → ℝ} {a A M : ℝ}

/-- The two slots of a launch, in order. Only the plus-noise slot is
tested in the lower bound, but both slots remain reserved. -/
abbrev Pair (m : ℕ) := Fin m × Fin m

def pairSet (p : Pair m) : Finset (Fin m) := {p.1,p.2}

/-- A table after the most recent update. `atTime` records the assigned
pair at every launch depth. Released pairs are simply ignored. -/
structure State (V : Type*) (m : ℕ) where
  table : Fin m → V → ℝ
  atTime : ℕ → Pair m

namespace State
variable (s : State V m)

/-- Slot mean formed without looking at the new noise. -/
def center (p : Pair m) (x : V) := (s.table p.1 x + s.table p.2 x) / 2

/-- Install a fresh perturbation at time `t`. -/
def put (t : ℕ) (p : Pair m) (u : V → ℝ) : State V m where
  table j := if j = p.1 then s.center p + u else
    if j = p.2 then s.center p - u else s.table j
  atTime := Function.update s.atTime t p

theorem left (t : ℕ) (p : Pair m) (u : V → ℝ) (x : V) :
    (s.put t p u).table p.1 x = s.center p x + u x := by simp [put]

theorem right (t : ℕ) {p : Pair m} (ne : p.1 ≠ p.2) (u : V → ℝ) (x : V) :
    (s.put t p u).table p.2 x = s.center p x - u x := by simp [put,ne.symm]

theorem off (t : ℕ) (p : Pair m) (u : V → ℝ) (j) (hj : j ∉ pairSet p) :
    (s.put t p u).table j = s.table j := by
  simp only [pairSet,mem_insert,mem_singleton,not_or] at hj
  simp [put,hj.1,hj.2]

/-- A pair avoiding every surviving older pair and respecting both
orders on the current station. -/
def Eligible (h : V → ℝ) (X : Set V) (old : Finset ℕ) (p : Pair m) : Prop :=
  p.1 ≠ p.2 ∧
  (∀ i ∈ old, ∀ j ∈ pairSet (s.atTime i), j ∉ pairSet p) ∧
  ∀ i ∈ pairSet p, ∀ j ∈ pairSet p, ∀ sign : Bool, ∀ x ∈ X, ∀ y ∈ X,
    let f := if sign then plus h s.table else minus h s.table
    f i x < f i y → f j x ≤ f j y

/-- At most two slots per old launch are unavailable. The sorting
permutation argument works on the remaining slots, before any new
perturbation is specified. -/
theorem exists_pair [Fintype V] (h : V → ℝ) (small : X.ncard ≤ k)
    (old : Finset ℕ) (budget : old.card ≤ capacity k)
    (many : 2 * capacity k + (Nat.factorial k)^2 < m) :
    ∃ p, s.Eligible h X old p := by
  let U := old.biUnion fun i => pairSet (s.atTime i)
  have bound : U.card ≤ old.card * 2 := by
    apply card_biUnion_le_card_mul
    intro i _
    exact card_le_two
  have free : (Nat.factorial k)^2 < (univ \ U).card := by
    have add := card_sdiff_add_card_eq_card (subset_univ U)
    rw [card_univ,Fintype.card_fin] at add
    omega
  let signs (i : Fin m) (sign : Bool) :=
    if sign then plus h s.table i else minus h s.table i
  obtain ⟨S,sub,size,ord⟩ := Law.select_slots (J := Bool) (n := 2) small _
    (by simpa using free) signs
  obtain ⟨i,j,ne,rfl⟩ := card_eq_two.mp size
  refine ⟨(i,j),ne,?_,?_⟩
  · intro a ha b hb mem
    exact (mem_sdiff.mp (sub mem)).2 (mem_biUnion.mpr ⟨a,ha,hb⟩)
  · intro a ha b hb sign
    cases sign
    · exact ord a ha b hb false
    · exact ord a ha b hb true

/-- Both inserted entries have the same value on the station where
the noise vanishes. Their total there is the incoming sum. -/
private theorem averaged {f g : Fin m → V → ℝ} {p : Pair m}
    (ne : p.1 ≠ p.2) (outside : ∀ i ∉ pairSet p, g i = f i)
    (order : ∀ i ∈ pairSet p, ∀ j ∈ pairSet p, ∀ x ∈ X, ∀ y ∈ X,
      f i x < f i y → f j x ≤ f j y)
    (same : ∀ x ∈ X, g p.1 x = g p.2 x)
    (mean : ∀ x ∈ X, f p.1 x + f p.2 x = 2 * g p.1 x) :
    Averaged X (pairSet p) f g := by
  refine ⟨outside,order,p.1,mem_insert_self ..,?_,?_⟩
  · intro i hi x hx
    rcases mem_insert.mp hi with eq | eq
    · rw [eq]
    · rw [mem_singleton.mp eq,same x hx]
  · intro x hx
    simpa only [pairSet,sum_pair ne,card_pair ne,Nat.cast_ofNat] using mean x hx

variable {s} {old : Finset ℕ} {p : Pair m}

/-- Exact summed traces for the chosen pair separately at both signs. -/
theorem Eligible.traces (hp : s.Eligible h X old p) (t : ℕ) (hu : ∀ x ∈ X, u x = 0) :
    Averaged X (pairSet p) (plus h s.table) (plus h (s.put t p u).table) ∧
    Averaged X (pairSet p) (minus h s.table) (minus h (s.put t p u).table) := by
  constructor
  · apply averaged hp.1 (fun i hi => by simp [plus,s.off t p u i hi])
      (fun i hi j hj => hp.2.2 i hi j hj true)
    · intro x hx
      simp [plus,left,right _ _ hp.1,hu x hx]
    · intro x hx
      simp [plus,left,hu x hx,center]
      ring
  · apply averaged hp.1 (fun i hi => by simp [minus,s.off t p u i hi])
      (fun i hi j hj => hp.2.2 i hi j hj false)
    · intro x hx
      simp [minus,left,right _ _ hp.1,hu x hx]
    · intro x hx
      simp [minus,left,hu x hx,center]
      ring

/-- The same operation is an averaging step in the quadratic list
invariant, simultaneously for values and increments. -/
theorem Eligible.update [PseudoMetricSpace V] (hp : s.Eligible h X old p)
    (t : ℕ) (mag : ∀ x, |u x| ≤ A)
    (lip : ∀ x y, |u x - u y| ≤ a * dist x y) :
    Update a A s.table (s.put t p u).table := by
  refine ⟨pairSet p,s.center p,s.off t p u,?_,?_,?_,?_⟩
  · intro x
    rw [pairSet,sum_pair hp.1,card_pair hp.1,Nat.cast_ofNat,center]
    ring
  · intro x
    rw [pairSet,sum_pair hp.1,card_pair hp.1,Nat.cast_ofNat,left,right _ _ hp.1]
    ring
  · intro j hj x
    simp only [pairSet,mem_insert,mem_singleton] at hj
    rcases hj with rfl | rfl
    · simpa only [left,add_sub_cancel_left] using mag x
    · rw [right _ _ hp.1,sub_right_comm,sub_self,zero_sub,abs_neg]
      exact mag x
  · intro j hj x y
    simp only [pairSet,mem_insert,mem_singleton] at hj
    rcases hj with rfl | rfl
    · simpa only [left,add_sub_cancel_left] using lip x y
    · rw [right _ _ hp.1,right _ _ hp.1,
        show (s.center p x - u x - s.center p x) - (s.center p y - u y - s.center p y) =
          -(u x - u y) by ring,abs_neg]
      exact lip x y

#print axioms left
#print axioms right
#print axioms off
#print axioms exists_pair
#print axioms Eligible.traces
#print axioms Eligible.update
end State

/-- An online rule for choosing the next pair. The arrivals are fixed by
geometry. Pair choice also reads the incoming state, but never reads
the perturbation to be installed in that pair. -/
structure Plan (T : Decomposition G n) (m : ℕ) (h : V → ℝ) (o : V) where
  initial : Fin m
  old : Fin (n+1) → Finset ℕ
  pick : Fin (n+1) → State V m → Pair m
  good : ∀ b (s : State V m), s.Eligible h (T.launchSet o b) (old b) (pick b s)

namespace Plan
variable {o : V} (D : Plan T m h o) (v : Fin (n+1) → V → ℝ)

/-- One plan can be used for *every* noise realization. At any station on
any branch its old list agrees with the prescribed retirement schedule. -/
theorem exists_plan [Fintype V] {l : V → V → ℝ} (P : Pieces T k) (gc : G.Connected)
    (hl : Problem.Lengths G l) (ho : o ∈ T.bag 0) (K : ℝ) (h : V → ℝ)
    (many : 2 * capacity (max 1 k) + (Nat.factorial (max 1 k)) ^ 2 < m) :
    let _ := hl.metric gc
    ∃ D : Plan T m h o, ∀ i, ∀ x, ∀ hx : x ∈ T.bag i, ∀ t ≤ (T.chain i).depth,
      D.old ((T.chain i).node t) = ((T.chain i).route P gc hl hx ho).old K t := by
  let _ := hl.metric gc
  obtain ⟨old,card,agree⟩ := Decomposition.arrivals P gc hl ho K
  choose pick good using fun b (s : State V m) =>
    s.exists_pair h (Decomposition.launch_small P o b) (old b) (card b) many
  exact ⟨⟨⟨0,by omega⟩,old,pick,good⟩,agree⟩

/-- Before a nonroot station, the state includes exactly the updates
on its strict ancestors. Unused time entries contain a dummy index. -/
def incoming (b : Fin (n+1)) : State V m :=
  if _hb : b = 0 then ⟨0,fun _ => (D.initial,D.initial)⟩ else
    let s := incoming (T.parent b)
    s.put (T.chain (T.parent b)).depth (D.pick (T.parent b) s) (v (T.parent b))
termination_by b.val
decreasing_by exact T.earlier b _hb

/-- The ordered pair used at the current launch. -/
def chosen (b : Fin (n+1)) := D.pick b (D.incoming v b)

/-- Table and pair history just after this station's update. -/
def outgoing (b : Fin (n+1)) :=
  (D.incoming v b).put (T.chain b).depth (D.chosen v b) (v b)

/-- Actual scalar table and actual changed slots for the sampler. -/
def table (b : Fin (n+1)) := (D.outgoing v b).table
def changed (b : Fin (n+1)) := pairSet (D.chosen v b)

/-- The scalar used in the two separator tests. -/
def level (b : Fin (n+1)) := plus h (D.table v b) (D.chosen v b).1

theorem level_eq (b : Fin (n+1)) (x : V) :
    D.level v b x = h x + ((D.incoming v b).center (D.chosen v b) x + v b x) := by
  simp only [level,plus,Pi.add_apply,table,outgoing,State.left]

theorem parent {b : Fin (n+1)} (hb : b ≠ 0) :
    D.incoming v b = D.outgoing v (T.parent b) := by
  rw [incoming,dite_eq_right hb]
  rfl

/-- The incoming state, including all pair choices, is fixed if the
noise is fixed at strictly earlier indices. Thus a grid coordinate can
still be averaged conditionally when testing the current launch. -/
theorem incoming_eq (w : Fin (n+1) → V → ℝ) (b : Fin (n+1)) (eq : ∀ a < b, v a = w a) :
    D.incoming v b = D.incoming w b := by
  by_cases hb : b = 0
  · rw [incoming,dite_eq_left hb,incoming,dite_eq_left hb]
  have earlier := T.earlier b hb
  have prev := incoming_eq w (T.parent b) (fun a ha => eq a (ha.trans earlier))
  rw [D.parent v hb,D.parent w hb]
  simp only [outgoing,chosen,prev,eq (T.parent b) earlier]
termination_by b.val
decreasing_by exact T.earlier b hb

section
variable [PseudoMetricSpace V]

private theorem history
    (size : ∀ b x, |v b x| ≤ A) (lip : ∀ b x y, |v b x - v b y| ≤ a * dist x y)
    (b : Fin (n+1)) :
    ReflTransGen (Update a A) 0 (D.table v b) := by
  have prev : ReflTransGen (Update a A) 0 (D.incoming v b).table := by
    by_cases hb : b = 0
    · rw [incoming,dite_eq_left hb]
    rw [D.parent v hb]
    exact history size lip (T.parent b)
  exact prev.tail ((D.good b (D.incoming v b)).update _ (size b) (lip b))
termination_by b.val
decreasing_by exact T.earlier b hb

/-- Apply the list bound on every branch. No compatibility with the
parent is required of the root, whose table includes its own update. -/
theorem prepared (ha : 0 ≤ a) (hA : 0 ≤ A)
    (scale : ((m : ℝ) - 1) * a ≤ 1)
    (cutoff : ∀ x, |h x| + ((m : ℝ) - 1) * A ≤ M)
    (vanish : ∀ b, ∀ x ∈ T.launchSet o b, v b x = 0)
    (size : ∀ b x, |v b x| ≤ A) (lip : ∀ b x y, |v b x - v b y| ≤ a * dist x y) :
    Prepared T M h dist (D.table v) (D.changed v) := by
  refine ⟨fun b => room_of_history ha hA cutoff (D.history v size lip b),?_,?_⟩
  · intro b i x y
    have bound := (list_bound ha hA (D.history v size lip b)).2.2 i x y
    rw [Fintype.card_fin] at bound
    exact bound.trans (mul_le_of_le_one_left dist_nonneg scale)
  · intro b hb
    have move := (D.good b (D.incoming v b)).traces (T.chain b).depth (vanish b)
    rw [Decomposition.launchSet,ite_eq_right hb] at move
    have prev : (D.incoming v b).table = D.table v (T.parent b) := congrArg State.table (D.parent v hb)
    rw [← prev]
    exact move

end
#print axioms exists_plan
#print axioms level_eq
#print axioms parent
#print axioms incoming_eq
#print axioms prepared
end Plan
end GNRS.Assembly.Schedule
