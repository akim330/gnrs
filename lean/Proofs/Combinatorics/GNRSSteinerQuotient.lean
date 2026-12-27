import Proofs.Combinatorics.GNRSSteinerData

/-!
# The terminal quotient with original distances on its edges

The vertex type of the minor is the given terminal set. An adjacency is
exactly an adjacency between two distinct fibers, so all surviving edges
are kept. For each edge, regardless of the witnessing original edge,
its new length is the original distance of its two terminal endpoints.
-/

noncomputable section
open scoped Classical
namespace GNRS.Steiner
open SimpleGraph Problem

variable {V : Type*} {G : SimpleGraph V} {l : V → V → ℝ}
  {K : Set V} {f : V → K} {r : V → ℝ} {b : ℝ} {t : ℕ}
  {P : Parameters b t} {x y : V}

/-- Contract equal labels and suppress loops. -/
def quotient (G : SimpleGraph V) (f : V → K) : SimpleGraph K where
  Adj a b := a ≠ b ∧ ∃ x y, f x = a ∧ f y = b ∧ G.Adj x y
  symm := ⟨by
    rintro _ _ ⟨h, x, y, hx, hy, e⟩
    exact ⟨h.symm, y, x, hy, hx, e.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Exact terminal distances in the input graph. -/
def weight (G : SimpleGraph V) (l : V → V → ℝ) (K : Set V) (a b : K) : ℝ :=
  distance G l a b

/-- Pullback of the distance of the terminal minor to the old vertices. -/
def D (G : SimpleGraph V) (l : V → V → ℝ) (f : V → K) (x y : V) : ℝ :=
  distance (quotient G f) (weight G l K) (f x) (f y)

/-- Full assignment with the pointwise displacement estimate. -/
structure Final (G : SimpleGraph V) (l : V → V → ℝ) (r : V → ℝ)
    (P : Parameters b t) (f : V → K) : Prop extends Labeled G K ∅ f where
  close : ∀ x, distance G l x (f x) ≤ P.L * r x

/-- Every walk projects to a sequence of adjacent or identical labels. -/
theorem projected (f : V → K) (p : G.Walk x y) : (quotient G f).Reachable (f x) (f y) := by
  induction p with
  | nil => exact .rfl
  | @cons x z y e _ ih =>
    by_cases he : f x = f z
    · rw [he]
      exact ih
    · have adj : (quotient G f).Adj (f x) (f z) := ⟨he, x, z, rfl, rfl, e⟩
      exact adj.reachable.trans ih

theorem Labeled.connected (gc : G.Connected) (H : Labeled G K ∅ f) :
    (quotient G f).Connected := by
  refine { preconnected := fun a b => ?_, nonempty := gc.nonempty.map f }
  obtain ⟨p⟩ := gc a b
  simpa only [(H.fixed a).2, (H.fixed b).2] using projected f p

/-- Mathlib's `Walk.induce` turns the witness to the terminal into a
path in the induced fiber. The fiber contains its terminal by name. -/
theorem Labeled.fiber (H : Labeled G K ∅ f) (a : K) :
    (G.induce {z | f z = a}).Connected := by
  rw [connected_iff_exists_forall_reachable]
  refine ⟨⟨a, (H.fixed a).2⟩, ?_⟩
  rintro ⟨x, hx⟩
  obtain ⟨p, hp⟩ := H.path x (Set.notMem_empty x)
  change f x = a at hx
  subst a
  exact (p.induce {z | f z = f x} (fun _ h => (hp _ h).2)).reachable.symm

theorem Labeled.minor (H : Labeled G K ∅ f) : Minor (quotient G f) G := by
  refine ⟨fun a => {z | f z = a}, H.fiber, ?_, ?_⟩
  · intro a b hab
    exact Set.disjoint_left.mpr fun _ ha hb => hab ((Eq.symm ha).trans hb)
  · rintro _ _ ⟨_, x, y, hx, hy, e⟩
    exact ⟨x, hx, y, hy, e⟩

variable [Fintype V]

theorem quotient_lengths (gc : G.Connected) (hl : Lengths G l) (f : V → K) :
    Lengths (quotient G f) (weight G l K) :=
  ⟨fun _ _ e => hl.dist_pos gc (fun h => e.ne (Subtype.ext h)), fun _ _ _ => hl.dist_symm gc _ _⟩

/-- The triangle inequality of the original metric on every walk of
the quotient proves noncontraction. -/
theorem Labeled.lower (gc : G.Connected) (hl : Lengths G l) (H : Labeled G K ∅ f)
    (a b : K) : distance G l a b ≤ distance (quotient G f) (weight G l K) a b := by
  obtain ⟨p, hp⟩ := (quotient_lengths gc hl f).shortest (H.connected gc) a b
  rw [distance_eq hp]
  exact along_walk (d := weight G l K) (fun _ => hl.dist_zero gc _)
    (fun _ _ _ => hl.triangle gc _ _ _) (fun _ _ _ => le_rfl) p

theorem Labeled.diag (gc : G.Connected) (hl : Lengths G l) (H : Labeled G K ∅ f)
    (x : V) : D G l f x x = 0 :=
  (quotient_lengths gc hl f).dist_zero (H.connected gc) _

theorem Labeled.tri (gc : G.Connected) (hl : Lengths G l) (H : Labeled G K ∅ f)
    (x y z : V) : D G l f x z ≤ D G l f x y + D G l f y z :=
  (quotient_lengths gc hl f).triangle (H.connected gc) _ _ _

/-- A single original edge pays for its own length and the two endpoint
displacements. If both endpoints receive the same label its cost is zero. -/
theorem Final.edge (gc : G.Connected) (hl : Lengths G l) (H : Final G l r P f)
    (e : G.Adj x y) : D G l f x y ≤ P.L * r x + l x y + P.L * r y := by
  have step : D G l f x y ≤ distance G l (f x) (f y) := by
    by_cases h : f x = f y
    · unfold D
      rw [h, (quotient_lengths gc hl f).dist_zero (H.connected gc), hl.dist_zero gc]
    · exact (quotient_lengths gc hl f).dist_le_edge (H.connected gc) ⟨h, x, y, rfl, rfl, e⟩
  linarith only [step, H.close x, H.close y, hl.dist_symm gc x (f x),
    hl.triangle gc (f x) x (f y), hl.triangle gc x y (f y), hl.dist_le_edge gc e]

#print axioms projected
#print axioms Labeled.connected
#print axioms Labeled.fiber
#print axioms Labeled.minor
#print axioms quotient_lengths
#print axioms Labeled.lower
#print axioms Labeled.diag
#print axioms Labeled.tri
#print axioms Final.edge

end GNRS.Steiner
