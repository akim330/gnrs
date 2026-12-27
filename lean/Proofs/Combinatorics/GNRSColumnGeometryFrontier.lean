import Proofs.Combinatorics.GNRSColumnGeometryCone
import Proofs.Combinatorics.GNRSColumnGeometryRoute

/-!
# The rooted frontier excludes both outerplanar obstructions

Cut all parent paths at a common positive radius. Above the cut,
contract the descendants of each first vertex at or above the cut.
The strict inner ball is adjacent to every such part. Thus the
contracted adjacency graph cannot have K₄ or K₂,₃ as a minor when
the input graph satisfies `TwoExcluded`.

A common-prefix switch above the cut has both bases in the same
part. A terminal switch whose bases are above the cut connects
equal or adjacent parts. The frontier graph is distinct from the
graph of all column copies. This argument does not supply a
noncrossing contour common to all cuts.
-/

noncomputable section
namespace GNRS.Column.Root
open SimpleGraph Problem Trace

variable {V : Type*} {G : SimpleGraph V} {l : V → V → ℝ} {o x y : V}
  (R : Root G l o) {r : ℝ}

/-- Lift a predecessor chain to any set containing its intermediate
vertices. A fixed point at the root requires no edge. -/
theorem ancestor_reach {S : Set V} (h : R.Ancestor x y) (hx : x ∈ S) (hy : y ∈ S)
    (closed : ∀ v, R.Ancestor x v → R.Ancestor v y → v ∈ S) :
    (G.induce S).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
  obtain ⟨n, hn⟩ := h
  induction n generalizing y with
  | zero =>
    change y = x at hn
    subst y
    exact .rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply] at hn
    have hp := closed _ ⟨n, hn⟩ (R.parent_ancestor y)
    have toParent := ih hp (fun v hv hv' =>
      closed v hv (R.trans hv' (R.parent_ancestor y))) hn
    by_cases h : y = o
    · have eq : R.parent y = y := by rw [h, R.fixed]
      simpa [eq] using toParent
    have e : (G.induce S).Adj ⟨R.parent y, hp⟩ ⟨y, hy⟩ := (R.step y h).1.symm
    exact toParent.trans e.reachable

/-- A first high vertex has a low parent. The endpoint at the
threshold belongs to the upper piece. -/
abbrev Front (r : ℝ) :=
  {v : V // r ≤ distance G l o v ∧ distance G l o (R.parent v) < r}

variable [Fintype V]

lemma ancestor_height (h : R.Ancestor x y) : distance G l o x ≤ distance G l o y := by
  rw [R.ancestor_dist h]
  exact le_add_of_nonneg_right (R.lengths.dist_nonneg R.connected _ _)

include R in
/-- The open inner ball is connected by paths descending to the root. -/
theorem inner_connected (hr : 0 < r) :
    (G.induce {v | distance G l o v < r}).Connected := by
  have ho : distance G l o o < r := (R.lengths.dist_zero R.connected o).trans_lt hr
  refine (connected_iff_exists_forall_reachable _).mpr ⟨⟨o, ho⟩, ?_⟩
  rintro ⟨v, hv⟩
  exact R.ancestor_reach (R.reaches_root v) ho hv
    (fun _ _ h => (R.ancestor_height h).trans_lt hv)

omit [Fintype V] in
/-- Descendant sets are connected by their parent paths. -/
theorem descendants_connected (x : V) :
    (G.induce {v | R.Ancestor x v}).Connected := by
  refine (connected_iff_exists_forall_reachable _).mpr ⟨⟨x, R.refl x⟩, ?_⟩
  rintro ⟨v, hv⟩
  exact R.ancestor_reach hv (R.refl x) hv (fun _ h _ => h)

/-- Different first high vertices cannot lie on one chain. -/
lemma front_antichain (i j : R.Front r) (h : R.Ancestor i.val j.val) : i = j := by
  obtain ⟨n, hn⟩ := h
  cases n with
  | zero => exact Subtype.ext hn.symm
  | succ n =>
    have hle := R.ancestor_height (x := i.val) (y := R.parent j.val) ⟨n, hn⟩
    exact (j.property.2.not_ge (i.property.1.trans hle)).elim

lemma front_unique {i j : R.Front r} (hi : R.Ancestor i.val x) (hj : R.Ancestor j.val x) :
    i = j := by
  rcases R.comparable hi hj with h | h
  · exact R.front_antichain i j h
  · exact (R.front_antichain j i h).symm

/-- The partition covers every high vertex, including ties. Choose
its lowest ancestor still above the cut. -/
theorem front_exists (hr : 0 < r) (hx : r ≤ distance G l o x) :
    ∃ i : R.Front r, R.Ancestor i.val x := by
  classical
  let S := Finset.univ.filter (fun v => R.Ancestor v x ∧ r ≤ distance G l o v)
  have mem (v : V) : v ∈ S ↔ R.Ancestor v x ∧ r ≤ distance G l o v := by simp [S]
  obtain ⟨v, hv, low⟩ := S.exists_min_image (distance G l o)
    ⟨x, (mem x).mpr ⟨R.refl x, hx⟩⟩
  obtain ⟨anc, h⟩ := (mem v).mp hv
  have ne : v ≠ o := by
    rintro rfl
    exact hr.not_ge (h.trans_eq (R.lengths.dist_zero R.connected _))
  refine ⟨⟨v, h, ?_⟩, anc⟩
  by_contra! bad
  exact (R.decreases ne).not_ge (low _ ((mem _).mpr
    ⟨R.trans (R.parent_ancestor v) anc, bad⟩))

/-- An actual cone minor of the original graph. Its apex is the
inner ball, and the outer parts are the disjoint descendant sets. -/
def frontier (hr : 0 < r) : Cone G (R.Front r) where
  apex := {v | distance G l o v < r}
  part i := {v | R.Ancestor i.val v}
  inner := R.inner_connected hr
  outer i := R.descendants_connected i.val
  separate i := Set.disjoint_left.mpr fun _ hv h =>
    (i.property.1.trans (R.ancestor_height h)).not_gt hv
  apart _ _ ne := Set.disjoint_left.mpr fun _ hi hj => ne (R.front_unique hi hj)
  attach i := by
    have ne : i.val ≠ o := by
      intro h
      have hv := i.property.1
      rw [h, R.lengths.dist_zero R.connected] at hv
      exact hr.not_ge hv
    exact ⟨R.parent i.val, i.property.2, i.val, R.refl i.val, (R.step i.val ne).1.symm⟩

/-- No topological theorem is needed for these two forbidden minors
of the rooted quotient. This includes the empty frontier. -/
theorem frontier_excluded (hr : 0 < r) (h : TwoExcluded G) :
    ¬ Minor (⊤ : SimpleGraph (Fin 4)) (R.frontier hr).graph ∧
    ¬ Minor (completeBipartiteGraph (Fin 2) (Fin 3)) (R.frontier hr).graph :=
  ⟨(R.frontier hr).no_four h, (R.frontier hr).no_two_three h⟩

/-- Project a switch occurring at or above the cut. Both bases are
assumed high. An arm whose base is below the cut has no common-prefix
switch at these heights and can only meet its terminal partner. -/
theorem frontier_switch (hr : 0 < r) {L : R.Links} {c d : R.Index} {t : ℝ}
    (sw : L.Switch c d t) (ht : r ≤ t) {i j : R.Front r}
    (hi : R.Ancestor i.val (R.base c)) (hj : R.Ancestor j.val (R.base d)) :
    i = j ∨ (R.frontier hr).graph.Adj i j := by
  rcases sw with ⟨_, v, hc, hd, hv⟩ | ⟨rfl, _⟩
  · obtain ⟨k, hk⟩ := R.front_exists hr (ht.trans hv.2)
    exact .inl ((R.front_unique hi (R.trans hk hc)).trans (R.front_unique (R.trans hk hd) hj))
  by_cases e : i = j
  · exact .inl e
  cases c with
  | inl v => exact .inl (R.front_unique hi hj)
  | inr a => exact .inr ⟨e, a.val.fst, hi, a.val.snd, hj, a.val.adj⟩

/-- A dangling arm has at most one possible partner above the cut.
This statement includes all extra zero-length leaves. -/
theorem low_base_switch {L : R.Links} {c d : R.Index} {t : ℝ} (sw : L.Switch c d t)
    (ht : r ≤ t) (h : distance G l o (R.base c) < r) : d = R.mate c := by
  rcases sw with ⟨_, _, hc, _, hv⟩ | ⟨e, _⟩
  · exact (h.not_ge ((ht.trans hv.2).trans (R.ancestor_height hc))).elim
  · exact e

#print axioms ancestor_reach
#print axioms ancestor_height
#print axioms inner_connected
#print axioms descendants_connected
#print axioms front_antichain
#print axioms front_unique
#print axioms front_exists
#print axioms frontier
#print axioms frontier_excluded
#print axioms frontier_switch
#print axioms low_base_switch

end GNRS.Column.Root
