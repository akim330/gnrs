import Proofs.Combinatorics.FacialSaturation
import Proofs.Combinatorics.CutOperations

/-!
# Replacing clique lengths by a prescribed smaller cut distance

The new distance is the minimum among the original route and routes
which use one prescribed shortcut. We show that it still admits a
strictly descending first edge on the original graph, so the exact
triangle result applies to it with the same rooted minor exclusion.
-/

noncomputable section
namespace GNRS.Facial
open SimpleGraph GNRS.Assembly

variable {V : Type*} {G : SimpleGraph V} {d : V → V → ℝ} {k : ℝ}

lemma Geodesic.pos (geo : Geodesic G d) {u v : V} (ne : u ≠ v) : 0 < d u v := by
  obtain ⟨z, _, lt, _⟩ := geo.step u v ne
  exact (geo.nonneg z v).trans_lt lt

/-- A route is direct or uses one ordered pair of clique vertices.
The set S need not be finite for this definition. -/
def Route (d : V → V → ℝ) (T : Law V) (S : Set V) (x y : V) (a : ℝ) : Prop :=
  a = d x y ∨ ∃ i ∈ S, ∃ j ∈ S, a = d x i + T.cost i j + d j y

/-- The shortest route description includes the upper bound for each
specific shortcut and a witness that one of the costs was attained. -/
structure Shortest (d : V → V → ℝ) (T : Law V) (S : Set V) (D : V → V → ℝ) : Prop where
  /-- A shortest route is attainable. -/
  attained : ∀ x y, Route d T S x y (D x y)
  /-- The old route remains an option. -/
  direct : ∀ x y, D x y ≤ d x y
  /-- One can travel to the first terminal, cross the clique and exit. -/
  via : ∀ x y i j, i ∈ S → j ∈ S → D x y ≤ d x i + T.cost i j + d j y

/-- Existence follows by minimizing over finitely many ordered pairs.
The direct option is handled explicitly even when S is empty. -/
private theorem choose_shortest [Finite V] (d : V → V → ℝ) (T : Law V) (S : Set V) :
    ∃ D, Shortest d T S D := by
  have point (x y : V) : ∃ a, Route d T S x y a ∧ a ≤ d x y ∧
      ∀ i j, i ∈ S → j ∈ S → a ≤ d x i + T.cost i j + d j y := by
    rcases S.eq_empty_or_nonempty with empty | ⟨z,hz⟩
    · exact ⟨d x y, Or.inl rfl, le_rfl, by simp [empty]⟩
    let f (p : V × V) := d x p.1 + T.cost p.1 p.2 + d p.2 y
    obtain ⟨⟨i,j⟩, ⟨hi,hj⟩, best⟩ := Set.exists_min_image (S ×ˢ S) f (Set.toFinite _)
      ⟨(z,z), hz, hz⟩
    rcases le_total (d x y) (f (i,j)) with direct | shorter
    · exact ⟨d x y, Or.inl rfl, le_rfl, fun u v hu hv => direct.trans (best (u,v) ⟨hu,hv⟩)⟩
    · exact ⟨f (i,j), Or.inr ⟨i,hi,j,hj,rfl⟩, shorter, fun u v hu hv => best (u,v) ⟨hu,hv⟩⟩
  choose D h using point
  exact ⟨D, fun x y => (h x y).1, fun x y => (h x y).2.1, fun x y => (h x y).2.2⟩

namespace Shortest
variable {D : V → V → ℝ} {T : Law V} {S : Set V}

/-- Reversing the witnessing route gives the reverse inequality. -/
private lemma swap (geo : Geodesic G d) (p : Shortest d T S D) (x y : V) :
    D x y ≤ D y x := by
  rcases p.attained y x with dir | ⟨i,hi,j,hj,via⟩
  · rw [dir, geo.sym]
    exact p.direct x y
  · linarith only [via, p.via x y j i hj hi, T.symm i j, geo.sym y i, geo.sym j x]

/-- At most one shortcut is needed even after concatenation. In the
two-shortcut case the middle segment is bounded below by the prescribed
distance between its endpoints, both of which lie in the clique. -/
private lemma tri (geo : Geodesic G d) (p : Shortest d T S D) (legal : Bounds d k S T)
    (x y z : V) : D x z ≤ D x y + D y z := by
  rcases p.attained x y with l | ⟨a,ha,b,hb,l⟩ <;>
    rcases p.attained y z with r | ⟨c,hc,e,he,r⟩
  · linarith only [l,r,p.direct x z, geo.tri x y z]
  · linarith only [l,r,p.via x z c e hc he, geo.tri x y c]
  · linarith only [l,r,p.via x z a b ha hb, geo.tri b y z]
  · linarith only [l,r,p.via x z a e ha he, geo.tri b y c,
      (legal b hb c hc).2, T.triangle a b e, T.triangle b c e]

/-- Comparing each segment with its unmodified length loses the
prescribed lower factor at most once. -/
private lemma low (geo : Geodesic G d) (p : Shortest d T S D) (legal : Bounds d k S T)
    (hk : 0 < k) (hk1 : k ≤ 1) (x y : V) : k * d x y ≤ D x y := by
  have direct (u v : V) := mul_le_of_le_one_left (geo.nonneg u v) hk1
  rcases p.attained x y with dir | ⟨a,ha,b,hb,via⟩
  · exact (direct x y).trans_eq dir.symm
  · linarith only [via, (legal a ha b hb).1, direct x a, direct b y,
      mul_le_mul_of_nonneg_left (geo.tri x a y) hk.le,
      mul_le_mul_of_nonneg_left (geo.tri a b y) hk.le]

/-- Excursions outside S cannot shorten its prescribed distances. -/
private lemma exact_on (geo : Geodesic G d) (p : Shortest d T S D)
    (legal : Bounds d k S T) (x : V) (hx : x ∈ S) (y : V) (hy : y ∈ S) :
    D x y = T.cost x y := by
  apply le_antisymm
  · linarith only [p.via x y x y hx hy, geo.diag x, geo.diag y]
  rcases p.attained x y with dir | ⟨a,ha,b,hb,via⟩
  · exact (legal x hx y hy).2.trans_eq dir.symm
  · linarith only [via, T.triangle x a y, T.triangle a b y,
      (legal x hx a ha).2, (legal b hb y hy).2]

/-- The first edge of a minimizing route either starts the old prefix
or is itself the clique edge. Strict positivity rules out a zero step. -/
private lemma geodesic (geo : Geodesic G d) (p : Shortest d T S D)
    (clique : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → G.Adj a b)
    (legal : Bounds d k S T) (hk : 0 < k) (hk1 : k ≤ 1) :
    Geodesic G D := by
  have lower := low geo p legal hk hk1
  have triangle := tri geo p legal
  refine ⟨fun x => ?_, fun x y => le_antisymm (swap geo p x y) (swap geo p y x),
    triangle, ?_⟩
  · have lo := lower x x
    rw [geo.diag x, mul_zero] at lo
    exact le_antisymm ((p.direct x x).trans_eq (geo.diag x)) lo
  intro x y ne
  have first (z : V) (adj : G.Adj x z) (up : D x z + D z y ≤ D x y) :
      ∃ v, G.Adj x v ∧ D v y < D x y ∧ D x y = D x v + D v y := by
    have pos := (mul_pos hk (geo.pos adj.ne)).trans_le (lower x z)
    exact ⟨z, adj, by linarith only [up,pos], le_antisymm (triangle x z y) up⟩
  by_cases dir : D x y = d x y
  · obtain ⟨z,adj,_,eq⟩ := geo.step x y ne
    exact first z adj (by linarith only [dir, eq, p.direct x z, p.direct z y])
  obtain ⟨a,ha,b,hb,via⟩ := (p.attained x y).resolve_left dir
  by_cases xa : x = a
  · subst a
    have xb : x ≠ b := by
      intro same
      subst b
      apply dir
      simpa [geo.diag] using via
    exact first b (clique x ha b hb xb) (by
      linarith only [via, geo.diag x, exact_on geo p legal x ha b hb, p.direct b y])
  obtain ⟨z,adj,_,eq⟩ := geo.step x a xa
  exact first z adj (by linarith only [via, eq, p.direct x z, p.via z y a b ha hb])

end Shortest

/-- Replacement is available for any size clique. The lower comparison
and the new geodesic property use the same ambient graph. -/
theorem shorten [Finite V] (geo : Geodesic G d) (T : Law V) (S : Set V)
    (clique : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → G.Adj a b)
    (legal : Bounds d k S T) (hk : 0 < k) (hk1 : k ≤ 1) :
    ∃ D, Geodesic G D ∧ (∀ x y, k * d x y ≤ D x y ∧ D x y ≤ d x y) ∧
      ∀ x ∈ S, ∀ y ∈ S, D x y = T.cost x y := by
  obtain ⟨D,p⟩ := choose_shortest d T S
  exact ⟨D, p.geodesic geo clique legal hk hk1,
    fun x y => ⟨p.low geo legal hk hk1 x y, p.direct x y⟩, p.exact_on geo legal⟩

end GNRS.Facial

#print axioms GNRS.Facial.Geodesic.pos
#print axioms GNRS.Facial.shorten
