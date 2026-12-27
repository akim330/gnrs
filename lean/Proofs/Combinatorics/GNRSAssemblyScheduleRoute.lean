import Proofs.Combinatorics.GNRSAssemblySchedule
import Proofs.Combinatorics.GNRSAssemblyMetric

/-!
# Station paths of an actual tree of pieces

For a chosen occurrence of a vertex, follow the tree back to the root.
Number the intervening adhesions from the root downwards, adjoining the
two singleton stations of §8 of `Papers/gnrs-article.tex`. The graph's
final metric makes these stations a `Schedule.Route`. The key fact is
that shortest paths to earlier stations meet each intermediate adhesion,
even when joining edges have been deleted.
-/

noncomputable section
namespace GNRS.Assembly.Decomposition
open SimpleGraph Problem Relation Metric

variable {V : Type*} {G : SimpleGraph V} {n k : ℕ} {T : Decomposition G n}
  {i a : Fin (n+1)} {x o : V} {l : V → V → ℝ}

/-- The path of original bags from the root to `i`. The function
`node` is used only on indices from zero through `depth`. -/
structure Chain (T : Decomposition G n) (i : Fin (n+1)) where
  depth : ℕ
  node : ℕ → Fin (n+1)
  root : node 0 = 0
  tip : node depth = i
  step : ∀ t < depth, node (t+1) ≠ 0 ∧ T.parent (node (t+1)) = node t

/-- Append each bag to the already constructed path to its parent. -/
def chain (T : Decomposition G n) (i : Fin (n+1)) : Chain T i := by
  by_cases hi : i = 0
  · exact ⟨0,fun _ => 0,rfl,hi.symm,by simp⟩
  · let C := T.chain (T.parent i)
    refine ⟨C.depth + 1,fun t => if t = C.depth + 1 then i else C.node t,
      by simp [C.root],by simp,?_⟩
    intro t ht
    rcases (Nat.le_of_lt_succ ht).eq_or_lt with eq | lt
    · subst t
      simp [hi,C.tip]
    · simpa only [ite_eq_right (show t + 1 ≠ C.depth + 1 by omega),
        ite_eq_right (show t ≠ C.depth + 1 by omega)] using C.step t lt
termination_by i.val
decreasing_by exact T.earlier i hi

namespace Chain
variable (C : Chain T i)

/-- Earlier positions in the path are ancestors. -/
theorem below {u t : ℕ} (ut : u ≤ t) (ht : t ≤ C.depth) :
    T.Below (C.node t) (C.node u) := by
  induction t with
  | zero =>
    have eq : u = 0 := by omega
    rw [eq]
    exact .refl
  | succ t ih =>
    rcases ut.eq_or_lt with eq | lt
    · rw [eq]
      exact .refl
    · exact ReflTransGen.head (C.step t ht) (ih (by omega) (by omega))

theorem increasing {u t : ℕ} (ut : u < t) (ht : t ≤ C.depth) :
    C.node u < C.node t := by
  have step := C.step u (ut.trans_le ht)
  have lt := T.earlier _ step.1
  rw [step.2] at lt
  exact lt.trans_le (C.below ut ht).le

theorem nonroot {t : ℕ} (pos : 0 < t) (ht : t ≤ C.depth) : C.node t ≠ 0 := by
  have h := C.increasing pos ht
  rw [C.root] at h
  exact h.ne'

/-- Every nonroot ancestor contributes its adhesion at a genuine
internal station, including the final bag's own input. -/
theorem occurs (h : T.Below i a) (ha : a ≠ 0) :
    ∃ s, 0 < s ∧ s ≤ C.depth ∧ C.node s = a := by
  have find (t : ℕ) (ht : t ≤ C.depth) (anc : T.Below (C.node t) a) :
      ∃ s, s ≤ t ∧ C.node s = a := by
    induction t with
    | zero =>
      have le := anc.le
      rw [C.root] at le
      exact ⟨0,le_rfl,C.root.trans (le_antisymm (Fin.zero_le a) le)⟩
    | succ t ih =>
      rcases ReflTransGen.cases_head anc with eq | ⟨z,⟨_,step⟩,earlier⟩
      · exact ⟨t+1,le_rfl,eq⟩
      · rw [(C.step t ht).2] at step
        subst z
        obtain ⟨s,st,eq⟩ := ih (by omega) earlier
        exact ⟨s,st.trans (Nat.le_succ _),eq⟩
  obtain ⟨s,sd,eq⟩ := find C.depth le_rfl (by rwa [C.tip])
  exact ⟨s,Nat.pos_of_ne_zero fun e => ha (eq.symm.trans (e ▸ C.root)),sd,eq⟩

/-- The initial vertex `o` is fixed at the root for all paths. Only the
last singleton depends on the chosen occurrence of the endpoint `x`. -/
def station (x o : V) (t : ℕ) : Set V :=
  if t = C.depth + 1 then {x} else if t = 0 then {o} else T.input (C.node t)

theorem internal {s : ℕ} (pos : 0 < s) (hs : s ≤ C.depth) :
    C.station x o s = T.input (C.node s) := by
  simp [station,show s ≠ C.depth + 1 by omega,pos.ne']

/-- Each station through the last adhesion belongs to its child bag,
with the initial singleton assigned to the root. -/
private theorem mem_bag {p : V} {t : ℕ} (ho : o ∈ T.bag 0) (ht : t ≤ C.depth)
    (hp : p ∈ C.station x o t) : p ∈ T.bag (C.node t) := by
  rcases Nat.eq_zero_or_pos t with eq | pos
  · subst t
    simp [station] at hp
    rwa [C.root,hp]
  · rw [C.internal pos ht] at hp
    exact ((input_iff (C.nonroot pos ht)).mp hp).1

variable [Fintype V] (P : Pieces T k) (gc : G.Connected) (hl : Lengths G l)
  (hx : x ∈ T.bag i) (ho : o ∈ T.bag 0)

include P in
omit [Fintype V] in
private theorem size (x o : V) (t : ℕ) (ht : t ≤ C.depth+1) :
    (C.station x o t).Nonempty ∧ (C.station x o t).ncard ≤ max 1 k := by
  rcases ht.eq_or_lt with eq | lt
  · simp [station,eq]
  rcases Nat.eq_zero_or_pos t with eq | pos
  · simp [station,eq]
  · rw [C.internal pos (by omega)]
    exact ⟨P.meets _ (C.nonroot pos (by omega)),(P.small _).trans (le_max_right ..)⟩

include gc hl hx ho in
/-- Any shortest path from a later to an earlier station meets every
strictly intervening station. The endpoints need not be nearest points. -/
theorem splits {u j t : ℕ} (uj : u < j) (jt : j < t) (ht : t ≤ C.depth+1)
    {p q : V} (hp : p ∈ C.station x o t) (hq : q ∈ C.station x o u) :
    ∃ z ∈ C.station x o j, distance G l p q = distance G l p z + distance G l z q := by
  have jd : j ≤ C.depth := by omega
  rw [C.internal (by omega) jd]
  have outside : ¬ T.Below (C.node u) (C.node j) :=
    fun h => (C.increasing uj jd).not_ge h.le
  have early := C.mem_bag ho (uj.le.trans jd) hq
  rcases ht.eq_or_lt with eq | lt
  · simp [station,eq] at hp
    subst p
    have late := C.below jd le_rfl
    rw [C.tip] at late
    exact split_distance gc hl late outside hx early
  · have td : t ≤ C.depth := by omega
    exact split_distance gc hl (C.below jt.le td) outside (C.mem_bag ho td hp) early

include P gc hl hx ho in
/-- Monotonicity required by the schedule. For each point of the earlier
station, a shortest path encounters the intermediate station at no larger
distance. This also covers the repeated-distance case. -/
theorem nested :
    let _ := hl.metric gc
    ∀ t ≤ C.depth+1, ∀ p ∈ C.station x o t, ∀ u j, u ≤ j → j ≤ t →
      infDist p (C.station x o j) ≤ infDist p (C.station x o u) := by
  let _ := hl.metric gc
  dsimp only
  intro t ht p hp u j uj jt
  rcases uj.eq_or_lt with eq | lt
  · rw [eq]
  rcases jt.eq_or_lt with eq | strict
  · rw [eq,infDist_zero_of_mem hp]
    exact infDist_nonneg
  apply (le_infDist (C.size P x o u (by omega)).1).mpr
  intro q hq
  obtain ⟨z,hz,eq⟩ := C.splits gc hl hx ho lt strict ht hp hq
  exact (infDist_le_dist_of_mem hz).trans
    ((le_add_of_nonneg_right (hl.dist_nonneg gc z q)).trans eq.ge)

/-- The route always includes the root and terminal singletons. Using
`max 1 k` covers decompositions of a single bag with bound `k = 0`. -/
def route (P : Pieces T k) (gc : G.Connected) (hl : Lengths G l)
    (hx : x ∈ T.bag i) (ho : o ∈ T.bag 0) :
    let _ := hl.metric gc
    Schedule.Route V (max 1 k) (C.depth+1) := by
  let _ := hl.metric gc
  refine ⟨fun t => (C.station x o t).toFinite.toFinset,?_,?_,?_⟩
  · intro t ht
    simpa using (C.size P x o t ht).1
  · intro t ht
    exact (Set.ncard_eq_toFinset_card _).ge.trans (C.size P x o t ht).2
  · intro t ht p hp u j uj jt
    simp only [Set.Finite.mem_toFinset] at hp
    simp only [Set.Finite.coe_toFinset]
    exact C.nested P gc hl hx ho t ht p hp u j uj jt

theorem route_station {s : ℕ} (hs : 0 < s) (hd : s ≤ C.depth) :
    let _ := hl.metric gc
    ((C.route P gc hl hx ho).P s : Set V) = T.input (C.node s) := by
  change ((C.station x o s).toFinite.toFinset : Set V) = _
  rw [Set.Finite.coe_toFinset,C.internal hs hd]

theorem route_leaf :
    let _ := hl.metric gc
    x ∈ (C.route P gc hl hx ho).P (C.depth+1) := by
  change x ∈ (C.station x o (C.depth+1)).toFinite.toFinset
  simp [station]

theorem route_root :
    let _ := hl.metric gc
    (C.route P gc hl hx ho).P 0 = {o} := by
  classical
  change (C.station x o 0).toFinite.toFinset = _
  ext v
  simp [station]

#print axioms chain
#print axioms below
#print axioms increasing
#print axioms nonroot
#print axioms occurs
#print axioms internal
#print axioms splits
#print axioms nested
#print axioms route
#print axioms route_station
#print axioms route_leaf
#print axioms route_root

end Chain
end GNRS.Assembly.Decomposition
