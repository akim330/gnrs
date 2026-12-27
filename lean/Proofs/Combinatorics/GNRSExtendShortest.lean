import Proofs.Combinatorics.GNRSExtendPaths

/-!
# Realizing the path condition with actual minimizing walks

Mathlib's `SimpleGraph.Walk.mem_support_iff_exists_append` provides
the order of two vertices on a walk. Minimum total cost then forces
their intrinsic separation along the walk to be the difference of
their two ambient distances to its start. This proves the input to
`sub:paths` for a union of geodesic vertex sets.
-/

noncomputable section
namespace GNRS.Extend
open SimpleGraph Problem

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {l : V → V → ℝ}
  {a b x y : V} {Z : Set V} {s : ℕ} {h : V → ℝ}
  (gc : G.Connected) (hl : Lengths G l)

include gc hl

/-- With the order of visits fixed, use the three successive segments
as distance upper bounds. Their total is the end-to-end distance. -/
lemma ordered_distance {p : G.Walk a b} (hp : Signed.Minimizes l p)
    (q : G.Walk a x) (r : G.Walk x y) (t : G.Walk y b)
    (he : p = q.append (r.append t)) :
    distance G l a y - distance G l a x = distance G l x y := by
  have hd := distance_eq hp
  rw [he, Signed.cost_append, Signed.cost_append] at hd
  linarith only [hd, hl.dist_le gc q, hl.dist_le gc r, hl.dist_le gc t,
    hl.triangle gc a y b, hl.triangle gc a x y]

/-- The support of a shortest walk is isometric to a subset of the
real line by distance from the start. -/
lemma shortest_line {p : G.Walk a b} (hp : Signed.Minimizes l p)
    (hx : x ∈ p.support) (hy : y ∈ p.support) :
    |distance G l a x - distance G l a y| = distance G l x y := by
  obtain ⟨q, r, he⟩ := Walk.mem_support_iff_exists_append.mp hx
  rw [he, Walk.mem_support_append_iff] at hy
  rcases hy with hy | hy
  · obtain ⟨u, v, hu⟩ := Walk.mem_support_iff_exists_append.mp hy
    rw [hu, ← Walk.append_assoc] at he
    rw [ordered_distance gc hl hp u v r he, abs_of_nonneg (hl.dist_nonneg gc _ _),
      hl.dist_symm gc y x]
  · obtain ⟨u, v, hu⟩ := Walk.mem_support_iff_exists_append.mp hy
    rw [hu] at he
    rw [abs_sub_comm, ordered_distance gc hl hp q u v he, abs_of_nonneg (hl.dist_nonneg gc _ _)]

/-- The ambient-law conclusion of `sub:paths` with an arbitrary
cover by shortest walks, including zero-edge walks. -/
theorem shortest_paths (hs : 0 < s)
    (hh : ∀ x y, |h x - h y| ≤ distance G l x y)
    (a b : Fin s → V) (p : ∀ i, G.Walk (a i) (b i))
    (hp : ∀ i, Signed.Minimizes l (p i)) (cover : ∀ x ∈ Z, ∃ i, x ∈ (p i).support) :
    Ambient (distance G l) Z h (1 / (8 * (s : ℝ))) := by
  let := hl.metric gc
  exact paths hs hh (fun i => {x | x ∈ (p i).support}) a
    (fun i _ hx _ hy => shortest_line gc hl (hp i) hx hy)
    (fun x hx => Set.mem_iUnion.mpr (cover x hx))

#print axioms ordered_distance
#print axioms shortest_line
#print axioms shortest_paths

end GNRS.Extend
