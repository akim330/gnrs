import Proofs.Combinatorics.GNRSChopTrip

/-!
# Distance to a root after deleting edges

For each connected piece use a shortest-path distance intrinsic to that
piece. This supplies both the padding estimate and access inside a band
to the first edge going below it. We use a single threshold lemma for
locating a representative and connecting it to the next branch of a
clique model.
-/

noncomputable section
namespace GNRS.Chop
open SimpleGraph

variable {V : Type*} [MetricSpace V] {G : SimpleGraph V} {U : Set V}
  {x y z : V} {a b r : ℝ}

/-- A radial distance on a region. Its values outside the region
are immaterial. The descent axiom records a minimizing walk. -/
structure Radial (G : SimpleGraph V) (U : Set V) where
  f : V → ℝ
  root : V
  mem : root ∈ U
  zero : f root = 0
  descent : ∀ x ∈ U, Trip G U x root (f x)
  edge : ∀ x ∈ U, ∀ y ∈ U, G.Adj x y → f x ≤ dist x y + f y

namespace Radial

/-- Form the intrinsic distance using real edge lengths.
It can be much larger than the inherited ambient distance. -/
theorem exists_of_connected [Fintype V] (hc : (G.induce U).Connected) :
    Nonempty (Radial G U) := by
  classical
  let o := Classical.choice hc.nonempty
  let l : U → U → ℝ := fun x y => dist x.val y.val
  have hl : Problem.Lengths (G.induce U) l :=
    ⟨fun _ _ e => dist_pos.mpr (fun h => e.ne (Subtype.ext h)),
     fun _ _ _ => dist_comm _ _⟩
  let d := Problem.distance (G.induce U) l
  let f := fun x => if h : x ∈ U then d ⟨x,h⟩ o else 0
  have eq (x : V) (hx : x ∈ U) : f x = d ⟨x,hx⟩ o := dite_eq_left hx
  refine ⟨⟨f, o.val, o.property, (eq _ o.property).trans (hl.dist_zero hc _), ?_, ?_⟩⟩
  · intro x hx
    obtain ⟨p, hp⟩ := hl.shortest hc ⟨x, hx⟩ o
    rw [eq x hx, show d ⟨x,hx⟩ o = _ from Problem.distance_eq hp]
    exact induced_trip p
  · intro x hx y hy e
    rw [eq x hx, eq y hy]
    have ha : (G.induce U).Adj ⟨x,hx⟩ ⟨y,hy⟩ := e
    exact (hl.triangle hc _ _ _).trans (add_le_add_left (hl.dist_le_edge hc ha) _)

variable (D : Radial G U)

lemma lower (p : Trip G U x y b) : D.f x ≤ b + D.f y := p.lip D.edge

lemma upper (p : Trip G U x y b) : D.f y ≤ b + D.f x := p.reverse.lip D.edge

lemma root_dist (hx : x ∈ U) : dist x D.root ≤ D.f x := (D.descent x hx).chord

/-- Locate the first edge crossing a level on a shortest path. The prefix
stays entirely between that level and the initial height. -/
lemma seek_aux (p : Trip G U x z b) (h : D.f x = b + D.f z)
    (hx : a ≤ D.f x) (hz : D.f z < a) :
    ∃ u ∈ U, ∃ v ∈ U, G.Adj u v ∧ a ≤ D.f u ∧ D.f v < a ∧
      Trip G {w ∈ U | a ≤ D.f w ∧ D.f w ≤ D.f x} x u (D.f x - D.f u) := by
  induction p with
  | stay => exact (not_lt_of_ge hx hz).elim
  | @step x y z l hu e p ih =>
    have h₁ := D.edge x hu y p.src e
    have h₂ := D.lower p
    have hs : D.f x = dist x y + D.f y := by linarith only [h, h₁, h₂]
    by_cases hya : D.f y < a
    · refine ⟨x, hu, y, p.src, e, hx, hya, ?_⟩
      rw [sub_self]
      exact .stay ⟨hu, hx, le_rfl⟩
    obtain ⟨u, hu', v, hv, f, ha, hb, q⟩ :=
      ih (by linarith only [h, hs]) (le_of_not_gt hya) hz
    refine ⟨u, hu', v, hv, f, ha, hb, ?_⟩
    have he : D.f x - D.f u = dist x y + (D.f y - D.f u) := by linarith only [hs]
    rw [he]
    exact .step ⟨hu, hx, le_rfl⟩ e (q.mono fun w hw => ⟨hw.1, hw.2.1,
      hw.2.2.trans (by linarith only [hs, dist_nonneg (x := x) (y := y)])⟩)

lemma seek (hx : x ∈ U) (ha : 0 < a) (hl : a ≤ D.f x) :
    ∃ u ∈ U, ∃ v ∈ U, G.Adj u v ∧ a ≤ D.f u ∧ D.f v < a ∧
      Trip G {w ∈ U | a ≤ D.f w ∧ D.f w ≤ D.f x} x u (D.f x - D.f u) :=
  D.seek_aux (D.descent x hx) (by rw [D.zero, add_zero]) hl (D.zero.trans_lt ha)

/-- The new branch set will be a strict sublevel well below the band. -/
lemma sublevel (ha : 0 < a) : (G.induce {w ∈ U | D.f w < a}).Connected := by
  have hm : D.root ∈ {w ∈ U | D.f w < a} := ⟨D.mem, D.zero.trans_lt ha⟩
  refine (connected_iff_exists_forall_reachable _).mpr ⟨⟨D.root, hm⟩, ?_⟩
  rintro ⟨x, hx⟩
  have p : Trip G {w ∈ U | D.f w < a} D.root x (D.f x) := by
    refine (D.descent x hx.1).reverse.restrict ?_
    intro z b q hb
    have he := D.upper q
    rw [D.zero, add_zero] at he
    exact ⟨q.dst, (he.trans hb).trans_lt hx.2⟩
  exact p.reachable _ _

end Radial

/-- The chopping argument first discards long edges. -/
def Short (G : SimpleGraph V) (r : ℝ) : Prop :=
  ∀ x y, G.Adj x y → dist x y ≤ r

/-- Every point can reach a marked subset `S` inside `U` at cost
at most `r`. The witness is a path in the current subgraph. -/
def Access (G : SimpleGraph V) (U S : Set V) (r : ℝ) : Prop :=
  ∀ x ∈ U, ∃ y ∈ S, ∃ b ≤ r, Trip G U x y b

/-- A piece made in one round is a component of an intrinsic band. -/
def Radial.band (D : Radial G U) (a r : ℝ) : Set V :=
  {w ∈ U | a ≤ D.f w ∧ D.f w < a + r}

/-- Upper endpoints of the edges crossing the lower boundary. -/
def Radial.front (D : Radial G U) (a : ℝ) : Set V :=
  {v ∈ U | a ≤ D.f v ∧ ∃ z ∈ U, G.Adj v z ∧ D.f z < a}

lemma Radial.access (D : Radial G U) (ha : 0 < a) :
    Access G (cell G (D.band a r) x) (D.front a) r := by
  intro y hy
  obtain ⟨hu, hl, hr⟩ := cell_sub _ _ _ hy
  obtain ⟨u, hu', v, hv, e, h₁, h₂, p⟩ := D.seek hu ha hl
  have q : Trip G (D.band a r) y u (D.f y - D.f u) :=
    p.mono fun w hw => ⟨hw.1, hw.2.1, hw.2.2.trans_lt hr⟩
  refine ⟨u, ⟨hu', h₁, v, hv, e, h₂⟩, D.f y - D.f u, by linarith only [hr, h₁], ?_⟩
  rw [cell_eq hy]
  exact q.in_cell

#print axioms Radial.exists_of_connected
#print axioms Radial.lower
#print axioms Radial.upper
#print axioms Radial.root_dist
#print axioms Radial.seek_aux
#print axioms Radial.seek
#print axioms Radial.sublevel
#print axioms Radial.access

end GNRS.Chop
