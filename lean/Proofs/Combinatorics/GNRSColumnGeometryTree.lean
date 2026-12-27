import Proofs.Combinatorics.GNRSProblem
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Common root paths on weighted trees

For the tree case of the radial law, the product
`(d(o,x) + d(o,y) - d(x,y)) / 2` is the height of the branching
vertex of the two paths from the root. Thus superlevel components
can be read off directly from the product.

We use Mathlib's `SimpleGraph.IsAcyclic.subsingleton_path` and
`SimpleGraph.Walk.support_toPath_subset_support`. All length statements
are about positive symmetric *real* edge weights as in `GNRSProblem`.
-/

noncomputable section
namespace GNRS.Column
open SimpleGraph Problem

variable {V : Type*} {G : SimpleGraph V} {l : V → V → ℝ} {o x y z w : V}

/-- A simple path in a forest is contained in every walk with the same
endpoints, since deleting loops produces the unique simple path. -/
theorem path_subset (forest : G.IsAcyclic) {p : G.Walk x y} (hp : p.IsPath)
    (q : G.Walk x y) : p.support ⊆ q.support := by
  classical
  have e : p = q.toPath.val :=
    Subtype.mk.inj (forest.subsingleton_path x y |>.elim ⟨p, hp⟩ q.toPath)
  rw [e]
  exact q.support_toPath_subset_support

/-- The three sides of a triangle in a tree have a common vertex.
Start at `x` on the path to `z` and stop at the first vertex on the
walk from `o` to `z`. Until then, the next vertex must also be on the
walk from `o` to `x`, by uniqueness of the simple path to `x`. -/
theorem tree_branch (forest : G.IsAcyclic) (p : G.Walk x z) (hp : p.IsPath)
    (a : G.Walk o x) (b : G.Walk o z) :
    ∃ w, w ∈ p.support ∧ w ∈ a.support ∧ w ∈ b.support := by
  classical
  induction p with
  | nil => exact ⟨_, Walk.start_mem_support _, a.end_mem_support, b.end_mem_support⟩
  | @cons u v t e q ih =>
    by_cases hu : u ∈ b.support
    · exact ⟨u, (q.cons e).start_mem_support, a.end_mem_support, hu⟩
    obtain ⟨hq, haway⟩ := (Walk.cons_isPath_iff e q).mp hp
    -- Reach v without u, then add the single edge back to u.
    let r := b.append q.reverse
    have hru : u ∉ r.toPath.val.support := by
      intro h
      have hh := r.support_toPath_subset_support h
      simp only [r, Walk.mem_support_append_iff, Walk.support_reverse,
        List.mem_reverse, hu, haway, or_self] at hh
    have hv : v ∈ a.support :=
      path_subset forest (r.toPath.property.concat hru e.symm) a
        (r.toPath.val.support_subset_support_concat _ r.toPath.val.end_mem_support)
    obtain ⟨m, hm, ha, hb⟩ := ih hq (a.takeUntil v hv) b
    exact ⟨m, q.support_subset_support_cons e hm, a.support_takeUntil_subset_support hv ha, hb⟩

variable [Fintype V]

/-- Every vertex of a minimizing walk splits its weighted distance. -/
theorem split_at_visit (gc : G.Connected) (hl : Lengths G l) {p : G.Walk x y}
    (hp : Signed.Minimizes l p) (hw : w ∈ p.support) :
    distance G l x y = distance G l x w + distance G l w y := by
  refine le_antisymm (hl.triangle gc x w y) ?_
  obtain ⟨q, r, h⟩ := Walk.mem_support_iff_exists_append.mp hw
  rw [distance_eq hp, h, Signed.cost_append]
  exact add_le_add (hl.dist_le gc q) (hl.dist_le gc r)

/-- The product is a lower bound for every height on a shortest path,
also in graphs with cycles. -/
theorem product_le_of_visit (gc : G.Connected) (hl : Lengths G l) (o : V)
    {p : G.Walk x y} (hp : Signed.Minimizes l p) (hw : w ∈ p.support) :
    (distance G l o x + distance G l o y - distance G l x y) / 2 ≤ distance G l o w := by
  rw [split_at_visit gc hl hp hw, hl.dist_symm gc x w]
  linarith only [hl.triangle gc o w x, hl.triangle gc o w y]

/-- An arbitrary walk from x to z must visit the branch point, whose
height equals the rooted product exactly. For a tree this proves the
converse to the preceding bound at the minimum of a shortest path. -/
theorem product_attained (tree : G.IsTree) (hl : Lengths G l) (o : V)
    (p : G.Walk x z) : ∃ w ∈ p.support, distance G l o w =
      (distance G l o x + distance G l o z - distance G l x z) / 2 := by
  obtain ⟨a, ha⟩ := hl.shortest tree.connected o x
  obtain ⟨b, hb⟩ := hl.shortest tree.connected o z
  obtain ⟨q, hq⟩ := hl.shortest tree.connected x z
  obtain ⟨r, hr, hle⟩ := Signed.reduce_cost l (fun t => hl.cost_nonneg t.walk) q
  have hr' : Signed.Minimizes l r := fun s => hle.trans (hq s)
  obtain ⟨v, hv, hax, hbz⟩ := tree_branch tree.isAcyclic r hr a b
  refine ⟨v, path_subset tree.isAcyclic hr p hv, ?_⟩
  rw [split_at_visit tree.connected hl ha hax, split_at_visit tree.connected hl hb hbz,
    split_at_visit tree.connected hl hr' hv, hl.dist_symm tree.connected x v]
  ring

/-- Strong triangle inequality for the rooted product. Concatenate
the two shortest walks and apply attainment to their union. -/
theorem min_product_le (tree : G.IsTree) (hl : Lengths G l) (o x y z : V) :
    min ((distance G l o x + distance G l o y - distance G l x y) / 2)
      ((distance G l o y + distance G l o z - distance G l y z) / 2) ≤
      (distance G l o x + distance G l o z - distance G l x z) / 2 := by
  obtain ⟨p, hp⟩ := hl.shortest tree.connected x y
  obtain ⟨q, hq⟩ := hl.shortest tree.connected y z
  obtain ⟨v, hv, he⟩ := product_attained tree hl o (p.append q)
  rw [← he]
  rcases (Walk.mem_support_append_iff p q).mp hv with h | h
  · exact (min_le_left _ _).trans (product_le_of_visit tree.connected hl o hp h)
  · exact (min_le_right _ _).trans (product_le_of_visit tree.connected hl o hq h)

#print axioms path_subset
#print axioms tree_branch
#print axioms split_at_visit
#print axioms product_le_of_visit
#print axioms product_attained
#print axioms min_product_le

end GNRS.Column
