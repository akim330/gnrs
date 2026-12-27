import Proofs.Combinatorics.GNRSColumnGeometryContour
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

/-!
# Noncrossing link graphs exclude the three-connector obstruction

This is the outerplanarity input to the two-portal argument of the
pinned `geometry.tex`. A straight chord order passes through arbitrary
branch-set minors by choosing one representative per branch. Indeed,
two disjoint connected sets cannot alternate. In K₂,₃, two vertices
on the larger side must lie in the same arc between the other two,
which forces a crossing.

We use Mathlib's `SimpleGraph.connected_induce_union` to join touching
branches, and `SimpleGraph.reachable_iff_reflTransGen` to find a first
exit in a connected set. No topological embedding theorem is assumed.
-/

namespace GNRS.Column
open SimpleGraph Problem Separation.Packing

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A numbering whose chords have no alternating endpoints. -/
structure OuterOrder (G : SimpleGraph V) where
  rank : V → ℕ
  inj : Function.Injective rank
  chords : ∀ a b x y, G.Adj a b → G.Adj x y → rank a < rank x → rank x < rank b →
    ¬ (rank y < rank a ∨ rank b < rank y)

namespace OuterOrder
variable (D : OuterOrder G) {A B : Set V} {a b x y : V}

/-- An edge witnessing a change of a predicate along a connected
induced subset. -/
lemma exit (h : (G.induce A).Connected) (ha : a ∈ A) (hb : b ∈ A)
    (P : V → Prop) (start : P a) (finish : ¬ P b) :
    ∃ u ∈ A, ∃ v ∈ A, G.Adj u v ∧ P u ∧ ¬ P v := by
  have path := (reachable_iff_reflTransGen _ _).mp (h ⟨a, ha⟩ ⟨b, hb⟩)
  have word : Word (G.induce A).Adj (fun _ => True) ⟨a, ha⟩ ⟨b, hb⟩ :=
    ⟨trivial, Relation.ReflTransGen.mono (fun _ _ e => ⟨trivial, e, trivial⟩) _ _ path⟩
  obtain ⟨u, v, _, _, e, hu, hv⟩ := word.exit (fun w => P w.val) start finish
  exact ⟨_, u.property, _, v.property, e, hu, hv⟩

/-- A chord whose endpoints are outside a connected set cannot split
that set between its two strict arcs. -/
lemma barrier (ca : (G.induce A).Connected) (ha : a ∈ A) (hb : b ∈ A)
    (e : G.Adj x y) (hx : x ∉ A) (hy : y ∉ A)
    (left : D.rank x < D.rank a) (right : D.rank a < D.rank y)
    (off : D.rank b < D.rank x ∨ D.rank y < D.rank b) : False := by
  obtain ⟨u, _, v, hv, step, inside, outside⟩ := exit ca ha hb
    (fun z => D.rank x < D.rank z ∧ D.rank z < D.rank y) ⟨left, right⟩ (by omega)
  have lo : D.rank v ≠ D.rank x := fun eq => hx (D.inj eq ▸ hv)
  have hi : D.rank v ≠ D.rank y := fun eq => hy (D.inj eq ▸ hv)
  exact D.chords _ _ _ _ e step inside.1 inside.2 (by omega)

/-- Two disjoint connected sets cannot alternate. Extract an actual
edge from the second set and apply the chord obstruction to the first. -/
theorem no_alternating (ca : (G.induce A).Connected) (cb : (G.induce B).Connected)
    (dis : Disjoint A B) (ha : a ∈ A) (hb : b ∈ A) (hx : x ∈ B) (hy : y ∈ B)
    (left : D.rank a < D.rank x) (right : D.rank x < D.rank b)
    (off : D.rank y < D.rank a ∨ D.rank b < D.rank y) : False := by
  obtain ⟨u, hu, v, hv, e, inside, outside⟩ := exit cb hx hy
    (fun z => D.rank a < D.rank z ∧ D.rank z < D.rank b) ⟨left, right⟩ (by omega)
  have uu : u ∉ A := fun h => Set.disjoint_left.mp dis h hu
  have vv : v ∉ A := fun h => Set.disjoint_left.mp dis h hv
  have lo : D.rank v ≠ D.rank a := fun eq => vv ((D.inj eq).symm ▸ ha)
  have hi : D.rank v ≠ D.rank b := fun eq => vv ((D.inj eq).symm ▸ hb)
  by_cases h : D.rank v < D.rank a
  · exact D.barrier ca ha hb e.symm vv uu h inside.1 (.inr inside.2)
  exact D.barrier ca hb ha e uu vv inside.2 (by omega) (.inl inside.1)

include D in
/-- Keep one representative per branch. An alternating pair of edges
of the minor gives two alternating disjoint connected unions. -/
theorem minor (m : Minor H G) : Nonempty (OuterOrder H) := by
  obtain ⟨B, conn, dis, touch⟩ := m
  have ne (i : W) : ∃ v, v ∈ B i := by
    obtain ⟨v, hv⟩ := (conn i).nonempty
    exact ⟨v, hv⟩
  choose f hf using ne
  have lift (i j : W) (e : H.Adj i j) : (G.induce (B i ∪ B j)).Connected := by
    obtain ⟨u, hu, v, hv, h⟩ := touch i j e
    exact connected_induce_union (conn i).preconnected (conn j).preconnected hu hv h
  refine ⟨⟨fun i => D.rank (f i), ?_, ?_⟩⟩
  · intro i j eq
    by_contra hn
    exact Set.disjoint_left.mp (dis i j hn) (hf i) ((D.inj eq).symm ▸ hf j)
  · intro i j k l e h a b off
    have pairs : Disjoint (B i ∪ B j) (B k ∪ B l) := by
      refine Set.disjoint_union_left.mpr ⟨Set.disjoint_union_right.mpr ⟨dis i k ?_, dis i l ?_⟩,
        Set.disjoint_union_right.mpr ⟨dis j k ?_, dis j l ?_⟩⟩ <;> intro eq <;> subst_vars <;> omega
    exact D.no_alternating (lift i j e) (lift k l h) pairs (.inl (hf i)) (.inr (hf j))
      (.inl (hf k)) (.inr (hf l)) a b off

/-- If x and y are both joined to a and b, they must be on opposite
arcs of the circle cut at a,b. First assume x precedes y. -/
lemma opposite_of_lt (ab : D.rank a < D.rank b) (xy : D.rank x < D.rank y)
    (ax : G.Adj a x) (ay : G.Adj a y) (bx : G.Adj b x) (by' : G.Adj b y)
    (same : (D.rank a < D.rank x ∧ D.rank x < D.rank b) ↔
      (D.rank a < D.rank y ∧ D.rank y < D.rank b)) : False := by
  have xa := D.inj.ne ax.ne
  have ya := D.inj.ne ay.ne
  have xb := D.inj.ne bx.ne
  have yb := D.inj.ne by'.ne
  by_cases h : D.rank a < D.rank x ∧ D.rank x < D.rank b
  · exact D.chords _ _ _ _ ay bx.symm h.1 xy (.inr (same.mp h).2)
  by_cases lo : D.rank y < D.rank a
  · exact D.chords _ _ _ _ ax.symm by'.symm xy lo (.inr ab)
  by_cases hi : D.rank b < D.rank x
  · exact D.chords _ _ _ _ ax by' ab hi (.inr xy)
  exact D.chords _ _ _ _ bx.symm ay (by omega) ab (.inr (by omega))

/-- Two endpoints cannot have three common neighbors. Whichever
two lie on the same open arc would force alternating edges. -/
theorem no_three (ab : D.rank a < D.rank b) (r : Fin 3 → V)
    (inj : Function.Injective r) (left : ∀ i, G.Adj a (r i))
    (right : ∀ i, G.Adj b (r i)) : False := by
  let side (i : Fin 3) := D.rank a < D.rank (r i) ∧ D.rank (r i) < D.rank b
  have diff (i j : Fin 3) (ne : i ≠ j) (same : side i ↔ side j) : False := by
    rcases (D.inj.ne (inj.ne ne)).lt_or_gt with h | h
    · exact D.opposite_of_lt ab h (left i) (left j) (right i) (right j) same
    · exact D.opposite_of_lt ab h (left j) (left i) (right j) (right i) same.symm
  have h01 := diff 0 1 (by decide)
  have h02 := diff 0 2 (by decide)
  have h12 := diff 1 2 (by decide)
  tauto

include D in
/-- A noncrossing graph has no K₂,₃ minor, in the branch-set sense
used by the GNRS statement. -/
theorem no_two_three : ¬ Minor (completeBipartiteGraph (Fin 2) (Fin 3)) G := by
  intro m
  obtain ⟨E⟩ := D.minor m
  have h := E.inj.ne (show (Sum.inl 0 : Fin 2 ⊕ Fin 3) ≠ Sum.inl 1 by decide)
  rcases h.lt_or_gt with e | e
  · exact E.no_three e Sum.inr Sum.inr_injective (by simp) (by simp)
  · exact E.no_three e Sum.inr Sum.inr_injective (by simp) (by simp)

#print axioms exit
#print axioms barrier
#print axioms no_alternating
#print axioms minor
#print axioms opposite_of_lt
#print axioms no_three
#print axioms no_two_three

end OuterOrder

namespace Root.Contour
variable {l : V → V → ℝ} {o : V} {R : Root G l o} (D : R.Contour)

/-- The graph of switches available in a prescribed height band. -/
def bandGraph (I : Set ℝ) : SimpleGraph R.Index where
  Adj i j := i ≠ j ∧ ∃ t ∈ I, D.links.Switch i j t
  symm := by
    constructor
    rintro i j ⟨ne, t, ht, h⟩
    exact ⟨ne.symm, t, ht, D.links.reverse_switch h⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The same contour works in every band, including disconnected
and degenerate ones. -/
def order (I : Set ℝ) : OuterOrder (D.bandGraph I) where
  rank := D.rank
  inj := D.inj
  chords := by
    rintro a b x y ⟨_, _, _, h⟩ ⟨_, _, _, e⟩
    exact D.noncrossing _ _ _ _ (D.switch_link h) (D.switch_link e)

/-- The exact forbidden minor used to bound the number of portals. -/
theorem band_excluded (I : Set ℝ) :
    ¬ Minor (completeBipartiteGraph (Fin 2) (Fin 3)) (D.bandGraph I) :=
  (D.order I).no_two_three

#print axioms bandGraph
#print axioms order
#print axioms band_excluded

end Root.Contour
end GNRS.Column
