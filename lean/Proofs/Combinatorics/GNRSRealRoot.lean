import Proofs.Combinatorics.GNRSRealCompact
import Proofs.Combinatorics.GNRSRealSubdivision

/-!
# Breakpoints of the distance to a root

In §3 of `Research/GNRSChangingLengths.md` the initial mesh includes
every point where the distance from a fixed vertex changes slope on
an edge. That distance is the minimum of two affine functions with
opposite unit slopes. Add their crossing point for each edge. On any
further refinement the root distance is tight on all new edges.
-/

noncomputable section
namespace GNRS.Trace.Tight
open SimpleGraph Windows

variable {V : Type*} {G : SimpleGraph V} (T : Tight G) [Fintype V] (o : V)

/-- Time when the routes through the two endpoints have equal length. -/
def breakpoint (v w : V) : ℝ := (T.vd o w + T.len v w - T.vd o v) / 2

/-- Include all ordered pairs to avoid deciding adjacency. For a nonedge
the path is just the constant first vertex. -/
def rootMarks : Finset T.Point :=
  (Set.finite_range fun p : V × V => T.path p.1 p.2 (T.breakpoint o p.1 p.2)).toFinset

lemma rootMark_mem (v w : V) : T.path v w (T.breakpoint o v w) ∈ T.rootMarks o :=
  (Set.Finite.mem_toFinset _).mpr ⟨(v,w), rfl⟩

lemma breakpoint_mem {v w : V} (e : G.Adj v w) :
    T.breakpoint o v w ∈ Set.Icc 0 (T.len v w) := by
  have h := T.vd_next o e.symm
  rw [← T.symm e] at h
  unfold breakpoint
  constructor <;> linarith only [h, T.vd_next o e]

/-- Root distance along an old edge, including its endpoints. -/
lemma root_edge {v w : V} (e : G.Adj v w) (up : T.h v < T.h w) {s : ℝ}
    (hs : s ∈ Set.Icc 0 (T.len v w)) :
    dist (T.network.pt o) (T.edge e up s) =
      min (T.vd o v + s) (T.vd o w + (T.len v w - s)) := by
  exact T.distance_edge (.vertex o) e up hs

variable {S : Finset T.Point} (hm : T.rootMarks o ⊆ S)
include hm

/-- Every new interval stays on one side of the crossing time. -/
lemma root_gap {x y : S} (a : T.Gap S x y) :
    dist x.val y.val = |dist (T.network.pt o) y.val - dist (T.network.pt o) x.val| := by
  have hcut : a.hi ≤ T.breakpoint o a.v a.w ∨ T.breakpoint o a.v a.w ≤ a.lo := by
    have h := hm (T.rootMark_mem o a.v a.w)
    rw [T.path_up a.e a.up] at h
    by_contra! he
    exact a.free _ ⟨he.2, he.1⟩ h
  have hl : a.lo ∈ Set.Icc 0 (T.len a.v a.w) := ⟨a.left, a.strict.le.trans a.right⟩
  have hr : a.hi ∈ Set.Icc 0 (T.len a.v a.w) := ⟨a.left.trans a.strict.le, a.right⟩
  rw [a.length_eq, ← a.src, ← a.dst, T.root_edge o a.e a.up hr, T.root_edge o a.e a.up hl]
  unfold breakpoint at hcut
  rcases hcut with h | h
  · rw [min_eq_left (by linarith only [h]), min_eq_left (by linarith only [h,a.strict]),
      add_sub_add_left_eq_sub, abs_of_pos (sub_pos.mpr a.strict)]
  · rw [min_eq_right (by linarith only [h,a.strict]), min_eq_right (by linarith only [h]),
      add_sub_add_left_eq_sub, sub_sub_sub_cancel_left, abs_sub_comm, abs_of_pos (sub_pos.mpr a.strict)]

/-- Adding every crossing point makes the distance to the root a second
tight height for the very same subdivision lengths. -/
theorem root_tight {x y : S} (e : (T.subdivision S).Adj x y) :
    dist x.val y.val = |dist (T.network.pt o) y.val - dist (T.network.pt o) x.val| := by
  rcases e with h | h <;> obtain ⟨a⟩ := h
  · exact T.root_gap o hm a
  · rw [dist_comm, abs_sub_comm]
    exact T.root_gap o hm a

omit hm in
/-- Choose one test mesh with the root breakpoints already included. -/
theorem root_mesh (W : Finset T.Point) (levels tests : Finset ℕ) (K : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset T.Point, W ⊆ S ∧ T.rootMarks o ⊆ S ∧ (∀ v, T.network.pt v ∈ S) ∧
      ∀ j ∈ levels, ∀ n ∈ tests, ∀ x : T.Point, ∃ y ∈ S,
        dist x y ≤ ε * Table.radius K j n / 10000 := by
  classical
  obtain ⟨S, h, hv, hs⟩ := T.test_mesh (W ∪ T.rootMarks o) levels tests K hε
  exact ⟨S, (Finset.union_subset_iff.mp h).1, (Finset.union_subset_iff.mp h).2, hv, hs⟩

#print axioms rootMark_mem
#print axioms breakpoint_mem
#print axioms root_edge
#print axioms root_gap
#print axioms root_tight
#print axioms root_mesh

end GNRS.Trace.Tight
