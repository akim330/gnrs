import Proofs.Combinatorics.GNRSRadialEnvelope

/-!
# Realizing a suffix envelope by reweighting the same graph

The construction in §3.4 of `Papers/gnrs-article.tex` contracts the
connected exterior to a root. We can keep every vertex and every edge.
Prescribe the old intrinsic distances on the exterior, add a large common
constant to the envelope elsewhere, and take the larger of an edge's new
height change and its original length times the suffix parameter. Every
vertex except the root has a strictly lower tight neighbor. In particular
a radial theorem for reweightings of this very graph suffices.
-/

noncomputable section
namespace GNRS.Trace.Radial
open SimpleGraph Problem

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {D : Tight G}
  {Z : Set V} {a : ℝ} {H p : V → ℝ} {x y o : V}

/-- Any shortest walk to the root supplies a first step, unless we
are already there. This applies also to the induced exterior. -/
lemma closer {l : V → V → ℝ} (hl : Lengths G l) (gc : G.Connected)
    (hne : x ≠ o) :
    ∃ w, G.Adj x w ∧ distance G l w o + l x w ≤ distance G l x o := by
  obtain ⟨q, hq⟩ := hl.shortest gc x o
  cases q with
  | nil => exact (hne rfl).elim
  | @cons _ w _ e q =>
    refine ⟨w, e, ?_⟩
    rw [distance_eq hq, Signed.cost_cons, add_comm]
    exact add_le_add_right (hl.dist_le gc q) _

/-- Choose the shift to dominate every possible incoming edge.
Its size is immaterial to distances along walks missing the exterior. -/
theorem shifted (conn : (G.induce Z).Connected) (ha : a ≤ 1)
    (F : Feasible D Z a H) (top : ∀ f, Feasible D Z a f → ∀ v, f v ≤ H v) :
    ∃ (o : V) (p : V → ℝ) (L : ℝ), p o = 0 ∧
      (∀ x ∉ Z, p x = L + H x) ∧
      ∀ x ≠ o, ∃ w, G.Adj x w ∧ p w + a * D.len x w ≤ p x := by
  classical
  obtain ⟨root⟩ := conn.nonempty
  let l (x y : Z) := D.len x y
  have hl : Lengths (G.induce Z) l :=
    ⟨fun v w e => D.pos _ _ e, fun _ _ e => D.symm e⟩
  let q (z : Z) := distance (G.induce Z) l z root
  let gap (b : V × Z) := q b.2 + a * D.len b.1 b.2 - H b.1
  obtain ⟨L, hL⟩ := (Set.finite_range gap).bddAbove
  let p (v : V) := if hv : v ∈ Z then q ⟨v, hv⟩ else L + H v
  have inside (z : Z) : p z = q z := by simp [p, z.property]
  have outside (x : V) (hx : x ∉ Z) : p x = L + H x := by simp [p, hx]
  refine ⟨root, p, L, (inside root).trans (hl.dist_zero conn _), outside, ?_⟩
  intro x ne
  by_cases hx : x ∈ Z
  · -- Travel within Z towards its root.
    let v : Z := ⟨x, hx⟩
    have nv : v ≠ root := fun e => ne (congrArg Subtype.val e)
    obtain ⟨w, e, t⟩ := closer hl conn nv
    refine ⟨w, e, ?_⟩
    change p w + a * D.len v w ≤ p v
    rw [inside, inside]
    exact (add_le_add_right (mul_le_of_le_one_left (D.pos _ _ e).le ha) _).trans t
  · rw [outside x hx]
    by_cases adj : ∃ z ∈ Z, G.Adj x z
    · -- The first step into Z has sufficient drop by the common shift.
      obtain ⟨z, hz, e⟩ := adj
      let w : Z := ⟨z, hz⟩
      refine ⟨w, e, ?_⟩
      rw [inside]
      exact sub_le_iff_le_add.mp (hL (Set.mem_range_self (f := gap) (x, w)))
    · -- Otherwise use the envelope predecessor, also outside Z.
      obtain ⟨w, e, t⟩ := predecessor F top hx adj
      have hw : w ∉ Z := fun h => adj ⟨w, h, e⟩
      exact ⟨w, e, by rw [outside w hw]; linarith only [t]⟩

/-- The modified lengths retain a positive fraction of every original
edge and dominate the prescribed height changes. -/
def modified (D : Tight G) (a : ℝ) (p : V → ℝ) (x y : V) : ℝ :=
  max (a * D.len x y) |p x - p y|

omit [Fintype V] in
lemma modified_lengths (D : Tight G) (ha : 0 < a) (p : V → ℝ) :
    Lengths G (modified D a p) := by
  constructor
  · exact fun _ _ e => (mul_pos ha (D.pos _ _ e)).trans_le (le_max_left _ _)
  · intro x y e
    rw [modified, modified, D.symm e, abs_sub_comm]

/-- A strictly descending tight neighbor at every nonroot vertex
forces the prescribed values to be the actual root distances. Select
a counterexample with smallest proposed value to avoid recursion on
walks or any lower bound on the minimum edge length. -/
theorem realization (D : Tight G) (ha : 0 < a) (zero : p o = 0)
    (desc : ∀ x ≠ o, ∃ w, G.Adj x w ∧ p w + a * D.len x w ≤ p x) :
    ∀ x, distance G (modified D a p) o x = p x := by
  classical
  let l := modified D a p
  have hl := modified_lengths D ha p
  have ub (x : V) : distance G l o x ≤ p x := by
    by_contra! bad
    let S := Finset.univ.filter (fun z => p z < distance G l o z)
    obtain ⟨v, hv, hm⟩ := Finset.exists_min_image S p
      ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, bad⟩⟩
    have err := (Finset.mem_filter.mp hv).2
    have ne : v ≠ o := by
      rintro rfl
      exact err.ne (zero.trans (hl.dist_zero D.connected _).symm)
    obtain ⟨w, e, t⟩ := desc v ne
    have hlt : p w < p v := by linarith only [t, mul_pos ha (D.pos _ _ e)]
    have hw : distance G l o w ≤ p w := by
      by_contra! h
      exact hlt.not_ge (hm w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    have eq : l w v = p v - p w := by
      unfold l modified
      rw [D.symm e.symm, abs_sub_comm, abs_of_pos (sub_pos.mpr hlt),
        max_eq_right (by linarith only [t])]
    have tri := (hl.triangle D.connected o w v).trans
      (add_le_add hw (hl.dist_le_edge D.connected e.symm))
    exact err.not_ge (tri.trans (by change p w + l w v ≤ p v; rw [eq]; linarith))
  intro x
  refine le_antisymm (ub x) ?_
  obtain ⟨q, hq⟩ := hl.shortest D.connected o x
  rw [distance_eq hq]
  have lower := along_walk (l := l) (d := fun v w => p w - p v)
    (fun _ => sub_self _) (fun _ _ _ => by linarith)
    (fun v w _ => (le_abs_self _).trans ((abs_sub_comm _ _).le.trans (le_max_right _ _))) q
  simpa only [zero, sub_zero] using lower

/-- Every edge retains at least the prescribed fraction of its length. -/
lemma modified_lower (D : Tight G) (ha : 0 < a) (p : V → ℝ) (x y : V) :
    a * distance G D.len x y ≤ distance G (modified D a p) x y := by
  obtain ⟨q, hq⟩ := (modified_lengths D ha p).shortest D.connected x y
  rw [distance_eq hq]
  exact (mul_le_mul_of_nonneg_left ((lengths D).dist_le D.connected q) ha.le).trans
    (Patch.cost_scale (fun _ _ _ => le_max_left _ _) q)

/-- Inside the complement of Z the common shift cancels, so all
edges on a walk there cost at most their old lengths. -/
lemma modified_walk {L : ℝ} (F : Feasible D Z a H) (ha : a ≤ 1)
    (same : ∀ x ∉ Z, p x = L + H x) (q : G.Walk x y)
    (away : ∀ z ∈ q.support, z ∉ Z) :
    Signed.cost (modified D a p) q ≤ Signed.cost D.len q := by
  induction q with
  | nil => exact le_rfl
  | @cons v w _ e q ih =>
    have hv := away v (Walk.start_mem_support _)
    have hq : ∀ z ∈ q.support, z ∉ Z :=
      fun z hz => away z (q.support_subset_support_cons e hz)
    have hw := hq w q.start_mem_support
    rw [Signed.cost_cons, Signed.cost_cons]
    refine add_le_add ?_ (ih hq)
    rw [modified, same v hv, same w hw, add_sub_add_left_eq_sub]
    refine max_le (mul_le_of_le_one_left (D.pos _ _ e).le ha) ?_
    exact (F.lip ha v w).trans ((lengths D).dist_le_edge D.connected e)

/-- One old geodesic avoiding the exterior suffices for the upper
distance estimate. Alternative shortest paths may enter it. -/
theorem modified_upper {L : ℝ} (F : Feasible D Z a H) (ha : 0 < a) (ha' : a ≤ 1)
    (same : ∀ x ∉ Z, p x = L + H x)
    (path : ∃ q : G.Walk x y, Signed.Minimizes D.len q ∧ ∀ z ∈ q.support, z ∉ Z) :
    distance G (modified D a p) x y ≤ distance G D.len x y := by
  obtain ⟨q, hq, away⟩ := path
  rw [distance_eq hq]
  exact ((modified_lengths D ha p).dist_le D.connected q).trans (modified_walk F ha' same q away)

#print axioms closer
#print axioms shifted
#print axioms modified_lengths
#print axioms realization
#print axioms modified_lower
#print axioms modified_walk
#print axioms modified_upper

end GNRS.Trace.Radial
