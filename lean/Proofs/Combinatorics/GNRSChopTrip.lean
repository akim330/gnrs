import Proofs.Combinatorics.GNRSProblem
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

/-!
# Paths inside a band for the Klein–Plotkin–Rao argument

The ambient distance is kept fixed for comparing marks from different
rounds. Distances to successive roots are intrinsic to the current piece
and can increase after a cut. We keep the *whole path* in the named set
even for a very short trip. Ambient closeness alone would give no control
on its excursion in a later intrinsic distance.

We use Mathlib's induced graph and `SimpleGraph.Reachable` for connectivity.
The predicate below records an exact additional length in the ambient
metric. It allows repeated vertices and arbitrary vertex subsets.
-/

noncomputable section
namespace GNRS.Chop
open SimpleGraph

variable {V : Type*} [MetricSpace V] {G : SimpleGraph V} {U W : Set V}
  {x y z : V} {a b : ℝ}

/-- A finite walk in `U` with length `a`. -/
inductive Trip (G : SimpleGraph V) (U : Set V) : V → V → ℝ → Prop
  | stay {x : V} (h : x ∈ U) : Trip G U x x 0
  | step {x y z : V} {a : ℝ} (h : x ∈ U) (e : G.Adj x y) (p : Trip G U y z a) :
      Trip G U x z (dist x y + a)

namespace Trip

lemma src (p : Trip G U x y a) : x ∈ U := by cases p <;> assumption

lemma dst (p : Trip G U x y a) : y ∈ U := by
  induction p with
  | stay h => exact h
  | step _ _ _ ih => exact ih

lemma chord (p : Trip G U x y a) : dist x y ≤ a := by
  induction p with
  | stay => exact (dist_self _).le
  | step _ _ _ ih => exact (dist_triangle _ _ _).trans (add_le_add_right ih _)

lemma edge (hx : x ∈ U) (hy : y ∈ U) (e : G.Adj x y) : Trip G U x y (dist x y) := by
  simpa only [add_zero] using Trip.step hx e (Trip.stay hy)

lemma append (p : Trip G U x y a) (q : Trip G U y z b) : Trip G U x z (a + b) := by
  induction p with
  | stay => rwa [zero_add]
  | step h e _ ih =>
    rw [add_assoc]
    exact .step h e (ih q)

lemma reverse (p : Trip G U x y a) : Trip G U y x a := by
  induction p with
  | stay h => exact .stay h
  | @step x y z a h e p ih =>
    rw [add_comm, dist_comm]
    exact ih.append (.edge p.src h e.symm)

lemma mono (p : Trip G U x y a) (h : U ⊆ W) : Trip G W x y a := by
  induction p with
  | stay hx => exact .stay (h hx)
  | step hx e _ ih => exact .step (h hx) e ih

lemma reachable (p : Trip G U x y a) (hx : x ∈ U) (hy : y ∈ U) :
    (G.induce U).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
  induction p with
  | stay => exact .rfl
  | @step x y z _ _ e q ih =>
    have ha : (G.induce U).Adj ⟨x, hx⟩ ⟨y, q.src⟩ := e
    exact ha.reachable.trans (ih q.src hy)

/-- Localize a walk using its length. The test `W` can depend on its
initial vertex and on the height in a later round. -/
lemma restrict (p : Trip G U x y a) (h : ∀ z b, Trip G U x z b → b ≤ a → z ∈ W) :
    Trip G W x y a := by
  induction p with
  | stay hx => exact .stay (h _ _ (.stay hx) le_rfl)
  | step hx e p ih =>
    refine .step (h _ _ (.stay hx) (dist_nonneg.trans (Trip.step hx e p).chord)) e (ih ?_)
    exact fun _ _ q hq => h _ _ (.step hx e q) (add_le_add_right hq _)

end Trip

/-- Component of a vertex using edges inside a specified set. -/
def cell (G : SimpleGraph V) (U : Set V) (x : V) : Set V :=
  {y | ∃ a, Trip G U x y a}

lemma mem_cell (G : SimpleGraph V) (hx : x ∈ U) : x ∈ cell G U x := ⟨_, .stay hx⟩

lemma cell_sub (G : SimpleGraph V) (U : Set V) (x : V) : cell G U x ⊆ U := by
  rintro y ⟨_, p⟩
  exact p.dst

lemma cell_eq (h : y ∈ cell G U x) : cell G U x = cell G U y := by
  obtain ⟨_, p⟩ := h
  ext z
  exact ⟨by rintro ⟨_, q⟩; exact ⟨_, p.reverse.append q⟩,
    by rintro ⟨_, q⟩; exact ⟨_, p.append q⟩⟩

lemma Trip.in_cell (p : Trip G U x y a) : Trip G (cell G U x) x y a :=
  p.restrict fun _ _ q _ => ⟨_, q⟩

lemma cell_connected (G : SimpleGraph V) (hx : x ∈ U) : (G.induce (cell G U x)).Connected := by
  refine (connected_iff_exists_forall_reachable _).mpr ⟨⟨x, mem_cell G hx⟩, ?_⟩
  rintro ⟨y, hy⟩
  obtain ⟨a, p⟩ := hy
  exact p.in_cell.reachable _ _

lemma induced_trip {u v : U} (p : (G.induce U).Walk u v) :
    Trip G U u.val v.val (Signed.cost (fun a b : U => dist a.val b.val) p) := by
  induction p with
  | @nil u => exact .stay u.property
  | @cons x y z e _ ih => exact .step x.property e ih

lemma trip_of_connected (h : (G.induce U).Connected) (hx : x ∈ U) (hy : y ∈ U) :
    ∃ a, Trip G U x y a := by
  obtain ⟨p⟩ := h ⟨x, hx⟩ ⟨y, hy⟩
  exact ⟨_, induced_trip p⟩

/-- Sum the edge estimates inside the current piece.
This also applies to the graph left after deleting long edges. -/
lemma Trip.lip (p : Trip G U x y a) {f : V → ℝ}
    (hl : ∀ v ∈ U, ∀ w ∈ U, G.Adj v w → f v ≤ dist v w + f w) :
    f x ≤ a + f y := by
  induction p with
  | stay => simp
  | step hx e p ih =>
    rw [add_assoc]
    exact (hl _ hx _ p.src e).trans (add_le_add_right ih _)

#print axioms Trip.src
#print axioms Trip.dst
#print axioms Trip.chord
#print axioms Trip.edge
#print axioms Trip.append
#print axioms Trip.reverse
#print axioms Trip.mono
#print axioms Trip.reachable
#print axioms Trip.restrict
#print axioms mem_cell
#print axioms cell_sub
#print axioms cell_eq
#print axioms Trip.in_cell
#print axioms cell_connected
#print axioms induced_trip
#print axioms trip_of_connected
#print axioms Trip.lip

end GNRS.Chop
