import Proofs.Combinatorics.GNRSHeightProperty
import Proofs.Combinatorics.GNRSTightScale

/-!
# Heredity of prescribed heights

For §11.4 of `Papers/gnrs-article.tex`, any inclusion preserving edges
is enough. Arbitrarily retract the larger vertex set onto the smaller
one. Reweight an edge by the distance between its images, or by one if
they coincide. The retraction is then nonexpanding, the inclusion is
an isometry, and composing with the retraction extends every height.

Mathlib supplies `Function.leftInverse_invFun` and the connectivity of
the induced subgraph on a component via `connected_toSimpleGraph`.
-/

noncomputable section
open scoped Classical
namespace GNRS.Problem
open SimpleGraph Assembly

variable {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
  {H : SimpleGraph W} {l : W → W → ℝ} {c : ℝ}

/-- Intrinsic distances obey any bound checked on edges, even for a
target function that is zero on some distinct pairs. -/
theorem Lengths.of_edges (hl : Lengths H l) (hc : H.Connected)
    {D : W → W → ℝ} (zero : ∀ w, D w w = 0)
    (tri : ∀ x y z, D x z ≤ D x y + D y z)
    (edge : ∀ x y, H.Adj x y → D x y ≤ l x y)
    (x y : W) : D x y ≤ distance H l x y := by
  obtain ⟨p, hp⟩ := hl.shortest hc x y
  exact (along_walk zero tri edge p).trans_eq (distance_eq hp).symm

/-- Reweight the larger graph so a given retraction is nonexpanding
and the distances between included vertices are unchanged. The map
need only preserve adjacency in the forward direction. -/
theorem Lengths.retract (hl : Lengths H l) (hc : H.Connected)
    (gc : G.Connected) (f : W → V) (edge : ∀ x y, H.Adj x y → G.Adj (f x) (f y))
    (g : V → W) (left : Function.LeftInverse g f) :
    ∃ w, Lengths G w ∧
      (∀ x y, distance H l (g x) (g y) ≤ distance G w x y) ∧
      ∀ x y, distance G w (f x) (f y) = distance H l x y := by
  let w (x y : V) := if g x = g y then (1 : ℝ) else distance H l (g x) (g y)
  have hw : Lengths G w := by
    constructor
    · intro x y _
      unfold w
      split
      · exact one_pos
      · exact hl.dist_pos hc ‹_›
    · intro x y _
      unfold w
      rw [eq_comm (a := g y), hl.dist_symm hc]
  have down : ∀ x y, distance H l (g x) (g y) ≤ distance G w x y := by
    apply hw.of_edges gc (fun x => hl.dist_zero hc (g x))
      (fun x y z => hl.triangle hc (g x) (g y) (g z))
    intro x y _
    unfold w
    split
    · rename_i h
      rw [h, hl.dist_zero hc]
      exact zero_le_one
    · exact le_rfl
  refine ⟨w, hw, down, fun x y => le_antisymm ?_ ?_⟩
  · apply hl.of_edges hc (fun u => hw.dist_zero gc (f u))
      (fun u v z => hw.triangle gc (f u) (f v) (f z))
    intro u v e
    apply (hw.dist_le_edge gc (edge u v e)).trans
    unfold w
    rw [left u, left v, ite_eq_right e.ne]
    exact hl.dist_le_edge hc e
  · simpa only [left x, left y] using down (f x) (f y)

/-- Heredity on connected subgraphs for all positive edge weightings. -/
theorem Prescribed.subgraph (hp : Prescribed G c) (hc : H.Connected)
    (f : W → V) (inj : Function.Injective f)
    (edge : ∀ x y, H.Adj x y → G.Adj (f x) (f y)) : Prescribed H c := by
  refine ⟨hc, ?_⟩
  intro l hl h hh
  let := hc.nonempty
  let g := Function.invFun f
  have left : Function.LeftInverse g f := Function.leftInverse_invFun inj
  obtain ⟨w, hw, down, eq⟩ := hl.retract hc hp.1 f edge g left
  obtain ⟨L, hm, hd⟩ := hp.2 w hw (h ∘ g) (fun x y => (hh _ _).trans (down x y))
  refine ⟨L.pullback f, ?_, ?_⟩
  · intro x y
    simpa only [Law.pullback_oneMass, Function.comp_apply, left x, left y] using hm (f x) (f y)
  · intro x y
    simpa only [Law.pullback_cost, eq] using hd (f x) (f y)

/-- A connected subgraph lands in one ambient component, even if the
subgraph omits a part of every vortex it meets. -/
theorem Componentwise.connected_subgraph (hp : Componentwise G c) (hc : H.Connected)
    (f : W → V) (inj : Function.Injective f)
    (edge : ∀ x y, H.Adj x y → G.Adj (f x) (f y)) : Prescribed H c := by
  obtain ⟨o⟩ := hc.nonempty
  let F : H →g G := ⟨f, fun {x y} => edge x y⟩
  let C := G.connectedComponentMk (f o)
  have mem (w : W) : f w ∈ C.supp :=
    ConnectedComponent.sound ((hc.preconnected w o).map F)
  exact (hp C).subgraph hc (fun w => ⟨f w, mem w⟩)
    (fun _ _ h => inj (congrArg Subtype.val h)) edge

/-- Full componentwise version, also valid for the empty subgraph. -/
theorem Componentwise.subgraph (hp : Componentwise G c)
    (f : W → V) (inj : Function.Injective f)
    (edge : ∀ x y, H.Adj x y → G.Adj (f x) (f y)) : Componentwise H c := by
  intro C
  exact hp.connected_subgraph C.connected_toSimpleGraph (fun x => f x.val)
    (fun _ _ h => Subtype.ext (inj h)) (fun _ _ e => edge _ _ e)

/-- In the connected case one can always pass to componentwise form. -/
theorem Prescribed.componentwise (hp : Prescribed G c) : Componentwise G c := by
  intro C
  exact hp.subgraph C.connected_toSimpleGraph Subtype.val Subtype.val_injective (fun _ _ e => e)

/-- A reweighted component can always invoke the common height bound. -/
theorem Componentwise.weaken (hp : Componentwise G c) {c' : ℝ} (h : c' ≤ c) :
    Componentwise G c' := fun C => (hp C).weaken h

#print axioms Lengths.of_edges
#print axioms Lengths.retract
#print axioms Prescribed.subgraph
#print axioms Componentwise.connected_subgraph
#print axioms Componentwise.subgraph
#print axioms Prescribed.componentwise
#print axioms Componentwise.weaken

end GNRS.Problem
