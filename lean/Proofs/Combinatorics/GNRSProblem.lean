import Proofs.Combinatorics.CutOperations
import Proofs.Combinatorics.SignedPotential
import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# The GNRS target and its two boundary interfaces

The target `GNRS.Problem.Conjecture` uses unweighted minor models and
arbitrary positive real undirected lengths on the host graph. The distance
is the infimum over all finite walks. Connectedness in Mathlib includes
nonemptiness. Only a finite real ℓ₁ target is needed, with its actual
metric from `PiLp`.

We prove attainment, the metric laws, reduction of arbitrary lengths
to distances on edges, and the conversion between a cut measure and
a map into real ℓ₁. No graph structure assumption enters the target.
-/

noncomputable section
namespace GNRS.Problem
open SimpleGraph Assembly

universe u v

variable {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A graph minor in the branch-set convention. An isolated vertex
still needs a nonempty branch set. Other adjacencies can be deleted. -/
def Minor (H : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  ∃ B : W → Set V,
    (∀ w, (G.induce (B w)).Connected) ∧
    (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
    ∀ i j, H.Adj i j → ∃ x ∈ B i, ∃ y ∈ B j, G.Adj x y

/-- Weights on nonedges are unrestricted and never used. -/
structure Lengths (G : SimpleGraph V) (l : V → V → ℝ) : Prop where
  pos : ∀ x y, G.Adj x y → 0 < l x y
  symm : ∀ x y, G.Adj x y → l x y = l y x

/-- Weighted shortest-path distance, used with connected graphs. -/
def distance (G : SimpleGraph V) (l : V → V → ℝ) (x y : V) : ℝ :=
  sInf (Set.range fun p : G.Walk x y => Signed.cost l p)

/-- A finite-dimensional real ℓ₁ space with counting measure on
the coordinate set. The map is automatically injective on a metric. -/
def Embeds (d : V → V → ℝ) (C : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (f : V → PiLp 1 (fun _ : ι => ℝ)),
    ∀ x y, d x y ≤ dist (f x) (f y) ∧ dist (f x) (f y) ≤ C * d x y

/-- The distortion constant is chosen before the host graph,
its number of vertices, and all edge lengths. -/
def Forbidding (H : SimpleGraph W) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ (V : Type u) [Fintype V] (G : SimpleGraph V),
    G.Connected → ¬ Minor H G →
    ∀ l : V → V → ℝ, Lengths G l → Embeds (distance G l) C

/-- Gupta–Newman–Rabinovich–Sinclair in the excluded-minor
form of §1 of `Research/GNRS.md`. This definition states the target. -/
def Conjecture : Prop :=
  ∀ (W : Type v) [Fintype W] (H : SimpleGraph W), Forbidding.{u,v} H

variable {l : V → V → ℝ} {x y : V}

/-- Evaluate the infimum using a walk that attains it. -/
theorem distance_eq {p : G.Walk x y} (hp : Signed.Minimizes l p) :
    distance G l x y = Signed.cost l p := by
  apply IsLeast.csInf_eq
  exact ⟨⟨p, rfl⟩, by rintro _ ⟨q, rfl⟩; exact hp q⟩

namespace Lengths

variable (hl : Lengths G l)

include hl in
lemma cost_nonneg (p : G.Walk x y) : 0 ≤ Signed.cost l p := by
  induction p with
  | nil => exact le_rfl
  | cons e _ ih => exact add_nonneg (hl.pos _ _ e).le ih

include hl in
lemma cost_zero (p : G.Walk x y) (h : Signed.cost l p = 0) : x = y := by
  cases p with
  | nil => rfl
  | cons e p => exact ((add_pos_of_pos_of_nonneg (hl.pos _ _ e) (hl.cost_nonneg p)).ne' h).elim

include hl in
lemma cost_reverse (p : G.Walk x y) : Signed.cost l p.reverse = Signed.cost l p := by
  induction p with
  | nil => rfl
  | cons e p ih =>
    rw [Walk.reverse_cons, Signed.cost_append, ih, Signed.cost_cons,
      Signed.cost_nil, add_zero, Signed.cost_cons, hl.symm _ _ e, add_comm]

variable [Fintype V] (gc : G.Connected)

include hl gc

/-- Finiteness allows deleting all nonnegative returns and minimizing
over a nonempty finite set of simple paths. -/
theorem shortest (x y : V) : ∃ p : G.Walk x y, Signed.Minimizes l p :=
  Signed.has_min gc l (fun r => hl.cost_nonneg r.walk) x y

lemma dist_le (p : G.Walk x y) : distance G l x y ≤ Signed.cost l p := by
  obtain ⟨q, hq⟩ := hl.shortest gc x y
  exact (distance_eq hq).le.trans (hq p)

lemma dist_le_edge (e : G.Adj x y) : distance G l x y ≤ l x y := by
  simpa only [Signed.cost_cons, Signed.cost_nil, add_zero] using
    hl.dist_le gc (.cons e .nil)

lemma dist_nonneg (x y : V) : 0 ≤ distance G l x y := by
  obtain ⟨p, hp⟩ := hl.shortest gc x y
  rw [distance_eq hp]
  exact hl.cost_nonneg p

lemma dist_zero (x : V) : distance G l x x = 0 :=
  le_antisymm (hl.dist_le gc (.nil : G.Walk x x)) (hl.dist_nonneg gc x x)

lemma eq_of_zero (h : distance G l x y = 0) : x = y := by
  obtain ⟨p, hp⟩ := hl.shortest gc x y
  exact hl.cost_zero p ((distance_eq hp).symm.trans h)

lemma dist_pos (h : x ≠ y) : 0 < distance G l x y :=
  (hl.dist_nonneg gc x y).lt_of_ne fun e => h (hl.eq_of_zero gc e.symm)

lemma dist_symm (x y : V) : distance G l x y = distance G l y x := by
  suffices ∀ a b, distance G l a b ≤ distance G l b a from
    le_antisymm (this x y) (this y x)
  intro a b
  obtain ⟨p, hp⟩ := hl.shortest gc b a
  exact (hl.dist_le gc p.reverse).trans_eq ((hl.cost_reverse p).trans (distance_eq hp).symm)

lemma triangle (x y z : V) :
    distance G l x z ≤ distance G l x y + distance G l y z := by
  obtain ⟨p, hp⟩ := hl.shortest gc x y
  obtain ⟨q, hq⟩ := hl.shortest gc y z
  rw [distance_eq hp, distance_eq hq, ← Signed.cost_append]
  exact hl.dist_le gc _

end Lengths

/-- The metric on the original vertices. We keep the instance local
to avoid confusing different length choices on the same type. -/
@[instance_reducible]
def Lengths.metric [Fintype V] (hl : Lengths G l) (gc : G.Connected) : MetricSpace V where
  dist := distance G l
  dist_self := hl.dist_zero gc
  dist_comm := hl.dist_symm gc
  dist_triangle := hl.triangle gc
  eq_of_dist_eq_zero := hl.eq_of_zero gc

/-- Bound any function satisfying the triangle inequality along a walk.
The ordered version also applies to directed distances. -/
theorem along_walk {d : V → V → ℝ} (diag : ∀ x, d x x = 0)
    (tri : ∀ x y z, d x z ≤ d x y + d y z)
    (hedge : ∀ x y, G.Adj x y → d x y ≤ l x y) (p : G.Walk x y) :
    d x y ≤ Signed.cost l p := by
  induction p with
  | nil => exact (diag _).le
  | cons e _ ih => exact (tri _ _ _).trans (add_le_add (hedge _ _ e) ih)

variable [Fintype V]

/-- The shortest distance between endpoints is a valid positive
reweighting of the edges. -/
theorem Lengths.reduced (hl : Lengths G l) (gc : G.Connected) :
    Lengths G (distance G l) :=
  ⟨fun _ _ e => hl.dist_pos gc e.ne, fun x y _ => hl.dist_symm gc x y⟩

/-- Replacing edge lengths by endpoint distances preserves the metric,
including when some edges are strictly longer than shortest paths. -/
theorem Lengths.reduce_eq (hl : Lengths G l) (gc : G.Connected) :
    distance G (distance G l) = distance G l := by
  have reduced := hl.reduced gc
  funext x y
  obtain ⟨p, hp⟩ := hl.shortest gc x y
  obtain ⟨q, hq⟩ := reduced.shortest gc x y
  apply le_antisymm
  · rw [distance_eq hp]
    exact along_walk (reduced.dist_zero gc) (reduced.triangle gc)
      (fun _ _ e => (reduced.dist_le_edge gc e).trans (hl.dist_le_edge gc e)) p
  · rw [distance_eq hq]
    exact along_walk (hl.dist_zero gc) (hl.triangle gc) (fun _ _ _ => le_rfl) q

/-- One real coordinate for each weighted binary row. -/
def coordinates (L : Law V) (x : V) : PiLp 1 (fun _ : L.Ω => ℝ) :=
  WithLp.toLp 1 (fun i => if L.bit i x then L.w i else 0)

omit [Fintype V] in
/-- The metric is the ℓ₁ metric on the coordinate space. -/
theorem dist_coordinates (L : Law V) (x y : V) :
    dist (coordinates L x) (coordinates L y) = L.cost x y := by
  rw [PiLp.dist_eq_of_L1, Law.cost]
  refine Finset.sum_congr rfl fun i _ => ?_
  change dist (if L.bit i x then L.w i else 0) (if L.bit i y then L.w i else 0) = _
  cases hx : L.bit i x <;> cases hy : L.bit i y <;>
    simp [Real.dist_eq, abs_of_nonneg (L.pos i)]

/-- The cut formulation used in the manuscript has exactly the same
constant as the finite real ℓ₁ target. The reverse implication uses
the finite scalar sweep from `CutOperations`. -/
theorem embeds_iff_cuts {d : V → V → ℝ} {C : ℝ} :
    Embeds d C ↔ ∃ L : Law V, ∀ x y, d x y ≤ L.cost x y ∧ L.cost x y ≤ C * d x y := by
  constructor
  · rintro ⟨ι, hι, f, hf⟩
    obtain ⟨L, hL⟩ := Law.coordinates Finset.univ (fun i x => (f x).ofLp i)
    refine ⟨L, fun x y => ?_⟩
    simpa only [PiLp.dist_eq_of_L1, Real.dist_eq, hL] using hf x y
  · rintro ⟨L, hL⟩
    exact ⟨L.Ω, L.finite, coordinates L, fun x y => by rw [dist_coordinates]; exact hL x y⟩

/-- The lower bound for a normalized law needs to hold for all pairs.
Its upper bound need only hold on edges. -/
theorem embeds_of_edge_bounds (gc : G.Connected) (hl : Lengths G l)
    (L : Law V) {c : ℝ} (hc : 0 < c)
    (lo : ∀ x y, c * distance G l x y ≤ L.cost x y)
    (hi : ∀ x y, G.Adj x y → L.cost x y ≤ l x y) :
    Embeds (distance G l) c⁻¹ := by
  refine embeds_iff_cuts.mpr ⟨L.scale c⁻¹ (inv_pos.mpr hc).le, ?_⟩
  intro x y
  obtain ⟨p, hp⟩ := hl.shortest gc x y
  rw [Law.scale_cost]
  refine ⟨(le_inv_mul_iff₀ hc).mpr (lo x y), ?_⟩
  rw [distance_eq hp]
  exact mul_le_mul_of_nonneg_left (along_walk L.cost_self L.triangle hi p) (inv_pos.mpr hc).le

omit [Fintype V] in
/-- An excluded graph can have isolated vertices or several components.
A clique model on its vertex count contains a model of that graph. -/
theorem minor_of_clique [Fintype W]
    (h : Minor (⊤ : SimpleGraph (Fin (Fintype.card W))) G) : Minor H G := by
  obtain ⟨B, conn, disj, touch⟩ := h
  let e := Fintype.equivFin W
  exact ⟨B ∘ e, fun i => conn (e i), fun i j h => disj _ _ (e.injective.ne h),
    fun i j ha => touch _ _ ((top_adj _ _).mpr (e.injective.ne ha.ne))⟩

/-- A sufficient input using reduced lengths. The minor restriction
is still explicit and uniform over arbitrarily large graphs. -/
def UniformCuts (k : ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (V : Type u) [Fintype V] (G : SimpleGraph V),
    G.Connected → ¬ Minor (⊤ : SimpleGraph (Fin k)) G →
    ∀ l : V → V → ℝ, Lengths G l → distance G l = l →
      ∃ L : Law V, (∀ x y, c * l x y ≤ L.cost x y) ∧
        ∀ x y, G.Adj x y → L.cost x y ≤ l x y

/-- End of the argument once the uniform cut theorem is proved.
Increasing the constant to one also handles singleton hosts. -/
theorem forbidding_of_uniformCuts [Fintype W] (H : SimpleGraph W)
    (h : UniformCuts.{u} (Fintype.card W)) : Forbidding.{u,v} H := by
  obtain ⟨c, hc, cuts⟩ := h
  refine ⟨max 1 c⁻¹, le_max_left _ _, ?_⟩
  intro V _ G gc excl l hl
  obtain ⟨L, lo, hi⟩ := cuts V G gc (fun m => excl (minor_of_clique m))
    (distance G l) (hl.reduced gc) (hl.reduce_eq gc)
  obtain ⟨ι, hι, f, hf⟩ := embeds_of_edge_bounds gc hl L hc lo
    (fun x y e => (hi x y e).trans (hl.dist_le_edge gc e))
  exact ⟨ι, hι, f, fun x y => ⟨(hf x y).1,
    (hf x y).2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hl.dist_nonneg gc x y))⟩⟩

theorem conjecture_of_uniformCuts (h : ∀ k, UniformCuts.{u} k) : Conjecture.{u,v} :=
  fun _ _ H => forbidding_of_uniformCuts H (h _)

omit [Fintype V] in
/-- The null excluded graph is a minor of every graph. -/
theorem empty_minor [IsEmpty W] (H : SimpleGraph W) (G : SimpleGraph V) : Minor H G :=
  ⟨fun _ => ∅, fun i => isEmptyElim i, fun i => isEmptyElim i, fun i => isEmptyElim i⟩

/-- A connected singleton host has an isometric constant map even if
the values of its length function on the diagonal are arbitrary. -/
theorem embeds_singleton [Subsingleton V] (gc : G.Connected) (hl : Lengths G l) :
    Embeds (distance G l) 1 := by
  refine ⟨Unit, inferInstance, fun _ => 0, fun x y => ?_⟩
  rw [Subsingleton.elim y x, hl.dist_zero gc]
  simp

#print axioms distance_eq
#print axioms Lengths.cost_nonneg
#print axioms Lengths.cost_zero
#print axioms Lengths.cost_reverse
#print axioms Lengths.shortest
#print axioms Lengths.dist_le
#print axioms Lengths.dist_le_edge
#print axioms Lengths.dist_nonneg
#print axioms Lengths.dist_zero
#print axioms Lengths.eq_of_zero
#print axioms Lengths.dist_pos
#print axioms Lengths.dist_symm
#print axioms Lengths.triangle
#print axioms Lengths.metric
#print axioms along_walk
#print axioms Lengths.reduced
#print axioms Lengths.reduce_eq
#print axioms dist_coordinates
#print axioms embeds_iff_cuts
#print axioms embeds_of_edge_bounds
#print axioms minor_of_clique
#print axioms forbidding_of_uniformCuts
#print axioms conjecture_of_uniformCuts
#print axioms empty_minor
#print axioms embeds_singleton

end GNRS.Problem
