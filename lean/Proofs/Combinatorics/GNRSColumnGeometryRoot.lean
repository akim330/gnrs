import Proofs.Combinatorics.GNRSProblem

/-!
# Rooted columns and the switches at the tips

For an arbitrary connected graph with positive symmetric lengths,
choose a predecessor of each nonroot vertex on a shortest path to
the root. Each vertex gets one column for the resulting root path.
The extra copies for internal vertices can be regarded as leaves
attached by length-zero edges. Each non-tree edge gets two additional
columns, one for each arm ending at its highest point. We keep both
incidences even when an arm has length zero.

This is the rooted metric construction of `geometry.tex`, lines
77–145 in the pinned planar source. No cyclic ordering of columns
is needed in this file. Mathlib's `SimpleGraph.Dart` provides the
two incidences and their reversal. `Function.iterate_add_apply`
implements concatenation of predecessor chains.
-/

noncomputable section
namespace GNRS.Column
open SimpleGraph Problem

variable {V : Type*} {G : SimpleGraph V} {l : V → V → ℝ} {o x y z : V}

/-- A shortest-path tree specified by the neighbor toward the root.
The parent of the root is itself and there is no loop edge. -/
structure Root (G : SimpleGraph V) (l : V → V → ℝ) (o : V) where
  connected : G.Connected
  lengths : Lengths G l
  parent : V → V
  fixed : parent o = o
  step : ∀ v, v ≠ o → G.Adj v (parent v) ∧
    distance G l o v = distance G l o (parent v) + l v (parent v)

/-- Minimizing walks from v to o produce the desired predecessors.
All choices are made once for the whole graph. -/
theorem rooted [Fintype V] (gc : G.Connected) (hl : Lengths G l) (o : V) :
    Nonempty (Root G l o) := by
  classical
  have pred (v : V) : ∃ w, (v = o → w = o) ∧ (v ≠ o → G.Adj v w ∧
      distance G l o v = distance G l o w + l v w) := by
    by_cases h : v = o
    · exact ⟨o, fun _ => rfl, fun hn => (hn h).elim⟩
    obtain ⟨p, hp⟩ := hl.shortest gc v o
    obtain ⟨w, e, q, rfl⟩ := Walk.exists_eq_cons_of_ne h p
    refine ⟨w, fun he => (h he).elim, fun _ => ⟨e, ?_⟩⟩
    have hm := distance_eq hp
    rw [Signed.cost_cons] at hm
    rw [hl.dist_symm gc o v, hl.dist_symm gc o w]
    linarith only [hm, hl.dist_le gc q, hl.triangle gc v w o, hl.dist_le_edge gc e]
  choose f hf hs using pred
  exact ⟨⟨gc, hl, f, hf o rfl, hs⟩⟩

namespace Root
variable (R : Root G l o)

/-- A vertex lies on its own predecessor chain. -/
def Ancestor (x y : V) : Prop := ∃ k : ℕ, R.parent^[k] y = x

theorem refl (x : V) : R.Ancestor x x := ⟨0, rfl⟩

theorem parent_ancestor (x : V) : R.Ancestor (R.parent x) x := ⟨1, rfl⟩

theorem trans (h : R.Ancestor x y) (h' : R.Ancestor y z) : R.Ancestor x z := by
  obtain ⟨m, hm⟩ := h
  obtain ⟨n, hn⟩ := h'
  exact ⟨m + n, by rw [Function.iterate_add_apply, hn, hm]⟩

/-- Two ancestors on a single column are comparable. -/
theorem comparable (hx : R.Ancestor x z) (hy : R.Ancestor y z) :
    R.Ancestor x y ∨ R.Ancestor y x := by
  obtain ⟨m, rfl⟩ := hx
  obtain ⟨n, rfl⟩ := hy
  rcases le_total n m with h | h
  · exact .inl ⟨m - n, by rw [← Function.iterate_add_apply, Nat.sub_add_cancel h]⟩
  · exact .inr ⟨n - m, by rw [← Function.iterate_add_apply, Nat.sub_add_cancel h]⟩

/-- Non-tree incidences retain their direction until the two matching
terminal points are identified. -/
abbrev Arm := {d : G.Dart // R.parent d.fst ≠ d.snd ∧ R.parent d.snd ≠ d.fst}

/-- The column for a vertex stops at that vertex before its free
upper tail. The column for an arm continues to its switch height. -/
abbrev Index := V ⊕ R.Arm

instance [Finite V] : Finite R.Index := by
  classical
  let _ := Fintype.ofFinite V
  exact inferInstanceAs (Finite (V ⊕ R.Arm))

/-- Last original vertex on a column. -/
def base : R.Index → V
  | .inl v => v
  | .inr d => d.val.fst

/-- Other column at a terminal switch. Vertex columns are fixed. -/
def mate : R.Index → R.Index
  | .inl v => .inl v
  | .inr d => .inr ⟨d.val.symm, d.property.2, d.property.1⟩

theorem mate_mate (c : R.Index) : R.mate (R.mate c) = c := by
  cases c with
  | inl => rfl
  | inr d => exact congrArg Sum.inr (Subtype.ext (Dart.symm_symm d.val))

/-- Height of the last switch. The line above this height is a tail. -/
def top : R.Index → ℝ
  | .inl v => distance G l o v
  | .inr d => (distance G l o d.val.fst + distance G l o d.val.snd +
      l d.val.fst d.val.snd) / 2

theorem top_mate (c : R.Index) : R.top (R.mate c) = R.top c := by
  cases c with
  | inl => rfl
  | inr d =>
    change (distance G l o d.val.snd + distance G l o d.val.fst +
      l d.val.snd d.val.fst) / 2 = _
    rw [← R.lengths.symm _ _ d.val.adj, add_comm (distance G l o d.val.snd)]
    rfl

/-- Vertical travel to a terminal switch. -/
def armLength (c : R.Index) : ℝ := R.top c - distance G l o (R.base c)

/-- Two arms retain the entire original edge length, even if the edge
itself is longer than the distance between its endpoints. -/
theorem arms_sum (d : R.Arm) :
    R.armLength (.inr d) + R.armLength (R.mate (.inr d)) = l d.val.fst d.val.snd := by
  unfold armLength
  rw [R.top_mate]
  simp only [top, base, mate, Dart.fst_symm]
  ring

variable [Fintype V]

omit [Fintype V] in
/-- The parent has strictly smaller height. -/
theorem decreases (hx : x ≠ o) : distance G l o (R.parent x) < distance G l o x := by
  obtain ⟨e, h⟩ := R.step x hx
  rw [h]
  exact lt_add_of_pos_right _ (R.lengths.pos _ _ e)

/-- Each parent chain reaches the root, by minimizing the height on
the finite set of its ancestors. -/
theorem reaches_root (v : V) : R.Ancestor o v := by
  classical
  let S := Finset.univ.filter (fun w => R.Ancestor w v)
  have mem (w : V) : w ∈ S ↔ R.Ancestor w v := by simp [S]
  obtain ⟨w, hw, least⟩ := S.exists_min_image (distance G l o) ⟨v, (mem v).mpr (R.refl v)⟩
  have anc := (mem w).mp hw
  by_cases h : w = o
  · rwa [h] at anc
  exact ((R.decreases h).not_ge (least _ ((mem _).mpr
    (R.trans (R.parent_ancestor w) anc)))).elim

/-- Travel on a predecessor chain realizes the graph distance exactly. -/
theorem ancestor_dist (h : R.Ancestor x y) :
    distance G l o y = distance G l o x + distance G l x y := by
  obtain ⟨n, rfl⟩ := h
  induction n generalizing y with
  | zero => simp [R.lengths.dist_zero R.connected]
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    by_cases hy : y = o
    · subst y
      rw [R.fixed]
      exact @ih o
    obtain ⟨e, h⟩ := R.step y hy
    have hle := R.lengths.dist_le_edge R.connected e
    rw [R.lengths.dist_symm R.connected y (R.parent y)] at hle
    linarith only [h, hle, @ih (R.parent y),
      R.lengths.triangle R.connected o (R.parent^[n] (R.parent y)) y,
      R.lengths.triangle R.connected (R.parent^[n] (R.parent y)) (R.parent y) y]

theorem top_ge (c : R.Index) : distance G l o (R.base c) ≤ R.top c := by
  cases c with
  | inl => exact le_rfl
  | inr d =>
    have h := R.lengths.dist_le_edge R.connected d.val.adj
    rw [R.lengths.dist_symm R.connected _ _] at h
    simp only [base, top]
    linarith only [h, R.lengths.triangle R.connected o d.val.snd d.val.fst]

/-- Any switch detour through the terminal tip costs at least the
direct distance between the two bases. -/
theorem between_bases (c : R.Index) :
    distance G l (R.base c) (R.base (R.mate c)) ≤ R.armLength c + R.armLength (R.mate c) := by
  cases c with
  | inl v =>
    change distance G l v v ≤ _
    simp [armLength, top, base, mate, R.lengths.dist_zero R.connected]
  | inr d =>
    rw [R.arms_sum]
    exact R.lengths.dist_le_edge R.connected d.val.adj

#print axioms rooted
#print axioms refl
#print axioms parent_ancestor
#print axioms trans
#print axioms comparable
#print axioms mate_mate
#print axioms top_mate
#print axioms arms_sum
#print axioms decreases
#print axioms reaches_root
#print axioms ancestor_dist
#print axioms top_ge
#print axioms between_bases

end Root
end GNRS.Column
