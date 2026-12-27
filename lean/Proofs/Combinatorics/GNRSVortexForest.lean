import Proofs.Combinatorics.GNRSVortexRoutes
import Proofs.Combinatorics.GNRSSteinerData

/-!
# The forest of shortest paths toward the perimeter

For `sub:cut` in `Papers/gnrs-article.tex`, the ordinary base vertices
form a subset `Y` of the vertices of the ambient graph `G`. Before
reaching the perimeter `T`, every edge from an ordinary vertex is a
base edge with both endpoints still in `Y`. Choose one predecessor
using a nearest terminal and any minimizing ambient walk. Its distance
to the perimeter decreases by exactly the edge length.
-/

noncomputable section
namespace GNRS.Vortex
open SimpleGraph Problem Steiner

variable {V : Type*} {G F : SimpleGraph V} {Y T : Set V} {l : V → V → ℝ}

/-- The base may omit edges between terminals. Only the first edge
of a route leaving a nonterminal needs to be a base edge. -/
def Before (G F : SimpleGraph V) (Y T : Set V) : Prop :=
  ∀ x ∈ Y, x ∉ T → ∀ y, G.Adj x y → y ∈ Y ∧ F.Adj x y

/-- Shortest-path forest on the ordinary base vertices. The nearest
distance is defined on the whole host, so it certifies minimality
against routes through the vortices as well. -/
structure Forest (G F : SimpleGraph V) (Y T : Set V) (l : V → V → ℝ) where
  connected : G.Connected
  lengths : Lengths G l
  sub : F ≤ G
  inside : T ⊆ Y
  radius : V → ℝ
  nearest : Nearest G l T radius
  tree : Descent Y
  value : ∀ x : Y, tree.height x = radius x
  stop : ∀ x : Y, tree.parent x = x ↔ (x : V) ∈ T
  edge : ∀ x : Y, tree.parent x ≠ x → F.Adj x (tree.parent x) ∧
    radius x = l x (tree.parent x) + radius (tree.parent x)

namespace Forest

/-- A nontrivial walk has a first edge and a suffix to the same
endpoint with the additive cost decomposition. -/
lemma first (l : V → V → ℝ) {x z : V} (ne : x ≠ z) (p : G.Walk x z) :
    ∃ y, G.Adj x y ∧ ∃ q : G.Walk y z, Signed.cost l p = l x y + Signed.cost l q := by
  cases p with
  | nil => exact (ne rfl).elim
  | cons e q => exact ⟨_, e, q, rfl⟩

variable [Fintype V]

/-- The one-step lower bound follows from the terminal witnessing
the minimum at the current vertex. The upper bound is the triangle
inequality for nearest-terminal distances. -/
theorem predecessor (gc : G.Connected) (hl : Lengths G l)
    (before : Before G F Y T) {r : V → ℝ} (hr : Nearest G l T r) (x : Y) :
    ∃ y : Y, (y = x ↔ (x : V) ∈ T) ∧
      (y ≠ x → F.Adj x y ∧ r x = l x y + r y) := by
  by_cases hx : (x : V) ∈ T
  · exact ⟨x, iff_of_true rfl hx, fun h => (h rfl).elim⟩
  obtain ⟨z, hz⟩ := hr.hit x
  obtain ⟨p, hp⟩ := hl.shortest gc x z
  obtain ⟨y, e, q, hq⟩ := first l (fun h : (x : V) = z => hx (h.symm ▸ z.property)) p
  obtain ⟨hy, he⟩ := before x x.property hx y e
  have ne : (⟨y, hy⟩ : Y) ≠ x := fun h => e.ne (congrArg Subtype.val h.symm)
  refine ⟨⟨y, hy⟩, iff_of_false ne hx, fun _ => ⟨he, ?_⟩⟩
  change r x = l x y + r y
  have h₁ := hr.lip gc hl x y
  have h₂ := (hr.le y z).trans (hl.dist_le gc q)
  linarith only [h₁, h₂, hl.dist_le_edge gc e, hz, distance_eq hp, hq]

/-- All predecessor choices are made together. A different choice
of minimizing walks can lead to a different forest. -/
theorem exists_forest (gc : G.Connected) (hl : Lengths G l)
    (sub : F ≤ G) (inside : T ⊆ Y) (ht : T.Nonempty)
    (before : Before G F Y T) : Nonempty (Forest G F Y T l) := by
  obtain ⟨r, hr⟩ := exists_nearest G l ht
  choose p stop edge using predecessor gc hl before hr
  let D : Descent Y := {
    parent := p
    height x := r x
    lower := by
      intro x hx
      obtain ⟨e, he⟩ := edge x hx
      linarith only [he, hl.pos _ _ (sub e)] }
  exact ⟨⟨gc, hl, sub, inside, r, hr, D, fun _ => rfl, stop, edge⟩⟩

variable (A : Forest G F Y T l)

omit [Fintype V] in
/-- The underlying forest uses only base edges. -/
lemma base_edge {x y : Y} (e : A.tree.graph.Adj x y) : F.Adj x y := by
  rcases e.2 with h | h
  · have he := (A.edge x (fun h' => e.ne (h'.symm.trans h))).1
    rwa [h] at he
  · have he := (A.edge y (fun h' => e.ne (h.symm.trans h'))).1
    rw [h] at he
    exact he.symm

/-- The natural map to the ambient graph. -/
def ambient : A.tree.graph →g G := ⟨Subtype.val, fun {_ _} e => A.sub (A.base_edge e)⟩

/-- The natural map to the base graph. -/
def base : A.tree.graph →g F := ⟨Subtype.val, fun {_ _} e => A.base_edge e⟩

lemma root_mem (x : Y) : (A.tree.root x : V) ∈ T :=
  (A.stop _).mp (A.tree.fixed x)

/-- Every tree of the forest has exactly one perimeter vertex. -/
theorem unique_terminal (x : Y) :
    ∃! z : Y, A.tree.graph.Reachable x z ∧ (z : V) ∈ T := by
  simpa only [A.stop] using A.tree.unique_root x

lemma terminal_zero {z : V} (hz : z ∈ T) : A.radius z = 0 := by
  have ht := A.nearest.le z ⟨z, hz⟩
  exact le_antisymm (ht.trans_eq (A.lengths.dist_zero A.connected z))
    (A.nearest.nonneg A.connected A.lengths z)

#print axioms first
#print axioms predecessor
#print axioms exists_forest
#print axioms base_edge
#print axioms root_mem
#print axioms unique_terminal
#print axioms terminal_zero

end Forest
end GNRS.Vortex
