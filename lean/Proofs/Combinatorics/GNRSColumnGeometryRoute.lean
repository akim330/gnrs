import Proofs.Combinatorics.GNRSColumnGeometryPotential

/-!
# Vertex isometry and ascending root paths in the column model

A finite route consists of vertical segments and switches. We use
the reflexive transitive closure `Relation.ReflTransGen` to connect
descendant columns at a common height by neighboring switches. For
isometry it suffices to use any symmetric link set connecting each
descendant block. In particular `allLinks` always exists. Obtaining
the special noncrossing contour of the planar construction is a
separate combinatorial problem.

Every graph walk lifts with the same length, and the potentials of
`GNRSColumnGeometryPotential` bound the length of every return route
to a graph vertex from below, including excursions into the tails.
This proves existence of column geodesics between graph vertices,
which is all that the directed variation argument uses.
-/

noncomputable section
namespace GNRS.Column.Root
open SimpleGraph Problem

variable {V : Type*} {G : SimpleGraph V} {l : V → V → ℝ} {o : V} (R : Root G l o)

/-- An admissible choice of links for common prefixes. In a plane
contour these can be restricted to consecutive columns. -/
structure Links where
  near : R.Index → R.Index → Prop
  symm : ∀ {i j}, near i j → near j i
  block : ∀ x c d, R.Ancestor x (R.base c) → R.Ancestor x (R.base d) →
    Relation.ReflTransGen
      (fun i j => near i j ∧ R.Ancestor x (R.base i) ∧ R.Ancestor x (R.base j)) c d

/-- An unrestricted choice of links, realizing the metric even
without any planarity hypothesis. -/
def allLinks : R.Links where
  near _ _ := True
  symm _ := trivial
  block _ _ _ hc hd := .single ⟨trivial, hc, hd⟩

namespace Links
variable {R} (L : R.Links) {c d f : R.Index} {s t u a b : ℝ} {x y : V}

/-- A switch is either on the common prefix or between matching
arm tips. The diagonal is harmless. -/
def Switch (c d : R.Index) (t : ℝ) : Prop :=
  (L.near c d ∧ ∃ x, R.Ancestor x (R.base c) ∧ R.Ancestor x (R.base d) ∧
    t ∈ Set.Icc 0 (distance G l o x)) ∨ (d = R.mate c ∧ t = R.top c)

theorem reverse_switch (h : L.Switch c d t) : L.Switch d c t := by
  rcases h with ⟨e, x, hc, hd, ht⟩ | ⟨rfl, rfl⟩
  · exact .inl ⟨L.symm e, x, hd, hc, ht⟩
  · exact .inr ⟨(R.mate_mate _).symm, (R.top_mate _).symm⟩

/-- Finite compositions of vertical travel and cost-free switches.
The final argument records the exact length. -/
inductive Route : R.Index → ℝ → R.Index → ℝ → ℝ → Prop
  | line (i : R.Index) (h k : ℝ) : Route i h i k |k - h|
  | switch {i j h} (hs : L.Switch i j h) : Route i h j h 0
  | chain {i h j k m r p q} : Route i h j k p → Route j k m r q → Route i h m r (p + q)

theorem reverse (h : L.Route c s d t a) : L.Route d t c s a := by
  induction h with
  | line i h k => rw [abs_sub_comm]; exact .line _ _ _
  | switch hs => exact .switch (L.reverse_switch hs)
  | chain _ _ ih ih' => rw [add_comm]; exact .chain ih' ih

theorem height_bound (h : L.Route c s d t a) : |t - s| ≤ a := by
  induction h with
  | line => exact le_rfl
  | switch => simp
  | @chain i h j k m r p q _ _ ih ih' =>
    rw [add_comm]
    exact (abs_sub_le r k h).trans (add_le_add ih' ih)

/-- Move between any two descendants using only the chosen links
at a single common height. -/
theorem prefix_route (hc : R.Ancestor x (R.base c)) (hd : R.Ancestor x (R.base d))
    (ht : t ∈ Set.Icc 0 (distance G l o x)) : L.Route c t d t 0 := by
  have h := L.block x c d hc hd
  clear hd
  induction h with
  | refl => simpa using Route.line (L := L) c t t
  | tail _ e ih =>
    have sw := Route.switch (L := L) (Or.inl ⟨e.1, x, e.2.1, e.2.2, ht⟩)
    simpa using ih.chain sw

variable [Fintype V]

/-- No switch leaves the bounded interval from the root to the tip.
In particular a non-neighbor switch is terminal at both ends. -/
theorem switch_bound (h : L.Switch c d t) : t ∈ Set.Icc 0 (R.top c) := by
  rcases h with ⟨_, x, hc, _, ht⟩ | ⟨_, rfl⟩
  · refine ⟨ht.1, ?_⟩
    linarith only [ht.2, R.ancestor_dist hc, R.top_ge c,
      R.lengths.dist_nonneg R.connected x (R.base c)]
  · exact ⟨(R.lengths.dist_nonneg R.connected o _).trans (R.top_ge c), le_rfl⟩

/-- Switching sets are compact, being finite unions of closed
intervals, possibly including an isolated terminal height. -/
theorem compact_switch (c d : R.Index) : IsCompact {t | L.Switch c d t} := by
  have eq : {t | L.Switch c d t} =
      (⋃ x : {v // L.near c d ∧ R.Ancestor v (R.base c) ∧ R.Ancestor v (R.base d)},
        Set.Icc 0 (distance G l o x.val)) ∪
      {t | d = R.mate c ∧ t = R.top c} := by
    ext t
    simp only [Switch, Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion, Subtype.exists]
    constructor
    · rintro (⟨e, x, hc, hd, ht⟩ | h)
      · exact .inl ⟨x, ⟨e, hc, hd⟩, ht⟩
      · exact .inr h
    · rintro (⟨x, ⟨e, hc, hd⟩, ht⟩ | h)
      · exact .inl ⟨e, x, hc, hd, ht⟩
      · exact .inr h
  rw [eq]
  refine (isCompact_iUnion fun _ => isCompact_Icc).union ?_
  by_cases e : d = R.mate c
  · simp [e]
  · simp [e]

/-- Every route dominates the displacement of every distance
potential, regardless of the number of changes of column. -/
theorem potential_bound (q : V) (h : L.Route c s d t a) :
    R.potential q d t - R.potential q c s ≤ a := by
  induction h with
  | line i h k => exact R.vertical q i h k
  | @switch i j h hs =>
    rcases hs with ⟨_, v, hi, hj, h'⟩ | ⟨rfl, rfl⟩
    · rw [R.prefix_switch q hi hj h'.2, sub_self]
    · rw [← R.tip_switch, sub_self]
  | chain _ _ ih ih' => linarith only [ih, ih']

/-- A route between original vertices is never shorter than their
graph distance. -/
theorem no_shortcut
    (h : L.Route (.inl x) (distance G l o x) (.inl y) (distance G l o y) a) :
    distance G l x y ≤ a := by
  have hh := L.potential_bound x h
  rwa [R.at_vertex, R.at_vertex, R.lengths.dist_zero R.connected, sub_zero] at hh

/-- Switch at the root and then ascend a single column. This also
works when the root is the only vertex. -/
theorem from_root (c : R.Index) (ht : 0 ≤ t) : L.Route (.inl o) 0 c t t := by
  have h : L.Route (.inl o) 0 c 0 0 :=
    L.prefix_route (R.reaches_root _) (R.reaches_root _) ⟨le_rfl, R.lengths.dist_nonneg R.connected _ _⟩
  simpa [abs_of_nonneg ht] using h.chain (.line c 0 t)

/-- Every graph vertex has a shortest path ascending from the root. -/
theorem ascending (v : V) :
    L.Route (.inl o) (distance G l o o) (.inl v) (distance G l o v) (distance G l o v) := by
  rw [R.lengths.dist_zero R.connected]
  exact L.from_root _ (R.lengths.dist_nonneg R.connected _ _)

/-- The original copy of a base vertex and its column representative
are joined by a chain of zero-cost switches. -/
theorem enter (c : R.Index) :
    L.Route (.inl (R.base c)) (distance G l o (R.base c)) c (distance G l o (R.base c)) 0 :=
  L.prefix_route (x := R.base c) (R.refl _) (R.refl _)
    ⟨R.lengths.dist_nonneg R.connected _ _, le_rfl⟩

/-- A single arm is realized by ascending from its base to its tip. -/
theorem rise (c : R.Index) :
    L.Route (.inl (R.base c)) (distance G l o (R.base c)) c (R.top c) (R.armLength c) := by
  simpa [armLength, abs_of_nonneg (sub_nonneg.mpr (R.top_ge c))] using
    (L.enter c).chain (.line _ _ (R.top c))

/-- A tree edge travels directly between consecutive heights. -/
theorem tree_edge (e : G.Adj x y) (h : R.parent x = y) :
    L.Route (.inl x) (distance G l o x) (.inl y) (distance G l o y) (l x y) := by
  have ne : x ≠ o := by
    rintro rfl
    exact e.ne (R.fixed.symm.trans h)
  have anc := R.parent_ancestor x
  have eq := (R.step x ne).2
  rw [h] at anc eq
  have sw : L.Route (.inl x) (distance G l o y) (.inl y) (distance G l o y) 0 :=
    L.prefix_route (x := y) anc (R.refl _) ⟨R.lengths.dist_nonneg R.connected _ _, le_rfl⟩
  have tr := (Route.line (L := L) (.inl x) (distance G l o x) (distance G l o y)).chain sw
  rwa [add_zero, abs_sub_comm, abs_of_nonneg (by linarith only [eq, R.lengths.pos x y e]),
    show distance G l o x - distance G l o y = l x y by linarith only [eq]] at tr

/-- A non-tree edge travels up one arm, switches at the terminal
height, and travels down the other. -/
theorem other_edge (d : R.Arm) :
    L.Route (.inl d.val.fst) (distance G l o d.val.fst)
      (.inl d.val.snd) (distance G l o d.val.snd) (l d.val.fst d.val.snd) := by
  let c : R.Index := .inr d
  have sw : L.Route c (R.top c) (R.mate c) (R.top c) 0 := .switch (.inr ⟨rfl, rfl⟩)
  have back := L.reverse (L.rise (R.mate c))
  rw [R.top_mate] at back
  have tr := ((L.rise c).chain sw).chain back
  rw [add_zero, R.arms_sum] at tr
  exact tr

/-- Lift each original edge, without any hypothesis that the edge
length equals the distance between its endpoints. -/
theorem edge (e : G.Adj x y) :
    L.Route (.inl x) (distance G l o x) (.inl y) (distance G l o y) (l x y) := by
  by_cases hx : R.parent x = y
  · exact L.tree_edge e hx
  by_cases hy : R.parent y = x
  · rw [R.lengths.symm x y e]
    exact L.reverse (L.tree_edge e.symm hy)
  exact L.other_edge ⟨⟨(x,y), e⟩, hx, hy⟩

/-- Lift walks without changing their cost. -/
theorem lift (p : G.Walk x y) :
    L.Route (.inl x) (distance G l o x) (.inl y) (distance G l o y) (Signed.cost l p) := by
  induction p with
  | @nil x =>
    simpa using Route.line (L := L) (.inl x) (distance G l o x) (distance G l o x)
  | cons e _ ih => exact (L.edge e).chain ih

/-- The original graph embeds isometrically, with attained distances. -/
theorem vertex_isometry (x y : V) :
    IsLeast {r | L.Route (.inl x) (distance G l o x) (.inl y) (distance G l o y) r}
      (distance G l x y) := by
  obtain ⟨p, hp⟩ := R.lengths.shortest R.connected x y
  refine ⟨?_, fun _ h => L.no_shortcut h⟩
  rw [distance_eq hp]
  exact L.lift p

#print axioms reverse_switch
#print axioms reverse
#print axioms height_bound
#print axioms prefix_route
#print axioms switch_bound
#print axioms compact_switch
#print axioms potential_bound
#print axioms no_shortcut
#print axioms from_root
#print axioms ascending
#print axioms enter
#print axioms rise
#print axioms tree_edge
#print axioms other_edge
#print axioms edge
#print axioms lift
#print axioms vertex_isometry

end Links
end GNRS.Column.Root
