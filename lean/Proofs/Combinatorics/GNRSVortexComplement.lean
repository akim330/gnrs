import Proofs.Combinatorics.GNRSVortexBoundaryParity

/-!
# A primal forest cannot separate the dual

For `sub:cut` of `Papers/gnrs-article.tex`, allow crossings of
all primal edges except those of a chosen forest. If two classes
of faces remained, the primal edges separating distinct classes
would be a nonempty forest. A longest path in this forest has
a leaf at its start, contradicting the flag parity argument.
-/

noncomputable section
namespace GNRS.Vortex.FlagMap
open SimpleGraph SimpleGraph.Walk

variable {W I : Type*} {G B : SimpleGraph W} (D : FlagMap G I)
  {S : Set (Sym2 W)}

/-- Crossing a separating edge at its opposite endpoint also
changes face class. -/
lemma other_end {i : I} (hi : ¬ D.dual S i (D.b i)) :
    ¬ D.dual S (D.a i) (D.b (D.a i)) := by
  rw [← D.ab]
  exact fun h => hi (D.dual_trans (D.dual_a i)
    (D.dual_trans h (D.dual_symm (D.dual_a (D.b i)))))

/-- Primal edges whose two sides still belong to distinct classes. -/
def separating (S : Set (Sym2 W)) : SimpleGraph W where
  Adj x y := ∃ i, D.tail i = x ∧ D.tail (D.a i) = y ∧ ¬ D.dual S i (D.b i)
  symm := by
    constructor
    rintro _ _ ⟨i, rfl, rfl, h⟩
    exact ⟨D.a i, rfl, by rw [D.aa], D.other_end h⟩
  loopless := by
    constructor
    rintro _ ⟨i, rfl, e, _⟩
    exact (D.adj i).ne e.symm

lemma separating_le (B : SimpleGraph W) :
    D.separating (G.edgeSet \ B.edgeSet) ≤ B := by
  rintro _ _ ⟨i, rfl, rfl, h⟩
  by_contra he
  exact h (D.dual_b ⟨D.edge_mem i, he⟩)

variable [Finite W]

/-- Even in a disconnected forest, a longest path starting in a
nontrivial component begins at a leaf. We use Mathlib's uniqueness
of the neighbor of a path start among vertices on that path. -/
lemma leaf (h : B.IsAcyclic) {x y : W} (e : B.Adj x y) :
    ∃ u, ∃! v, B.Adj u v := by
  have : Nonempty W := ⟨x⟩
  obtain ⟨u, v, p, hp, hm⟩ := exists_isPath_forall_isPath_length_le_length B
  have hl : 1 ≤ p.length := hm _ _ e.toWalk (IsPath.of_adj e)
  refine ⟨u, p.snd, p.adj_snd (not_nil_iff_lt_length.mpr hl), ?_⟩
  intro w ew
  apply h.eq_snd_of_adj_start hp ew
  by_contra hn
  have ht := hm _ _ (p.cons ew.symm) (hp.cons hn)
  rw [length_cons] at ht
  omega

variable [Finite I]

/-- The complement of any primal forest suffices to join all face
classes across their common edges. -/
theorem cross (h : B.IsAcyclic) (i : I) : D.dual (G.edgeSet \ B.edgeSet) i (D.b i) := by
  by_contra bad
  let S := G.edgeSet \ B.edgeSet
  have ha : (D.separating S).IsAcyclic := h.anti (D.separating_le B)
  have he : (D.separating S).Adj (D.tail i) (D.tail (D.a i)) := ⟨i, rfl, rfl, bad⟩
  obtain ⟨x, y, ⟨j, hx, hy, hj⟩, unique⟩ := leaf ha he
  obtain ⟨k, hk, ne, sep⟩ := D.second hj
  exact ne ((unique _ ⟨k, hk.trans hx, rfl, sep⟩).trans hy.symm)

/-- Dual connectivity with crossings forbidden on the primal
forest. Neither orientability nor a simple dual graph is assumed. -/
theorem complementary (gc : G.Connected) (h : B.IsAcyclic) (i j : I) :
    D.dual (G.edgeSet \ B.edgeSet) i j :=
  D.all_faces gc (D.cross h) i j

#print axioms other_end
#print axioms separating
#print axioms separating_le
#print axioms leaf
#print axioms cross
#print axioms complementary

end GNRS.Vortex.FlagMap
