import Proofs.Combinatorics.GNRSSteinerSkeleton

/-!
# Local invariants for a buffered construction

This implementation of the idea in Chang et al., arXiv:2308.00555,
§3, does not construct a decomposition tree. Group numbers run in
decreasing order of creation. Zero means unassigned. Each component
of unassigned vertices has a common bag of older groups, including
all visible groups and any invisible ones still awaiting a buffer.

A short walk avoiding groups older than `i` is guarded if, whenever
it can end at group `i` or a free point whose bag contains `i`, the
starting point also has `i` in its bag. This condition is preserved
by buffering. It will give a common entry on each short walk.

On the boundary of a free component each older bag entry reserves one
unit of the radius budget. When an invisible group is removed from the
bag only newer groups are allowed to expand, and they can spend this
unit. Thus the bound on the radius does not depend on the number of
rounds.
-/

noncomputable section
open scoped Classical
namespace GNRS.Steiner
open SimpleGraph Problem Finset

variable {V : Type*} {G : SimpleGraph V} {l : V → V → ℝ}
  {S : Set V} {x y : V} {d : ℝ} {h i j : ℕ}

/-- The labels and bags on the original vertices. -/
structure Stage (V : Type*) where
  rank : V → ℕ
  center : V → V
  bag : V → Finset ℕ

namespace Stage

variable (s : Stage V)

/-- Unassigned vertices. -/
def free : Set V := {x | s.rank x = 0}

/-- Next unused group number when the free set is nonempty. -/
def count : ℕ := s.free.ncard

/-- A short walk may start or end at the group, or at a vertex
which could still be assigned to it. -/
def accepts (i : ℕ) (y : V) : Prop :=
  s.rank y = i ∨ y ∈ s.free ∧ i ∈ s.bag y

/-- The vertices not assigned to a strictly older group. -/
def below (i : ℕ) : Set V := {z | s.rank z ≤ i}

/-- Old groups represented by edges of the original graph. -/
def touch (G : SimpleGraph V) (i j : ℕ) : Prop :=
  ∃ x y, s.rank x = i ∧ s.rank y = j ∧ G.Adj x y

/-- Both the group and the cluster name are fixed on the route. -/
def part (x : V) : Set V := {z | s.rank z = s.rank x ∧ s.center z = s.center x}

/-- Either the full radius bound or a boundary bound with reserves. -/
def front (G : SimpleGraph V) (x : V) (B : Finset ℕ) : Prop :=
  B = ∅ ∨ ∃ y ∈ s.free, G.Adj x y ∧ s.bag y = B

end Stage

/-- The older groups which may still cause group `i` to expand. -/
def older (B : Finset ℕ) (i : ℕ) : Finset ℕ := B.filter (i < ·)

/-- A path to the cluster center with an explicit number of unused
units of radius. -/
def Reaches (G : SimpleGraph V) (l : V → V → ℝ) (h : ℕ) (d : ℝ) (s : Stage V)
    (x : V) (n : ℕ) : Prop :=
  ∃ p : G.Walk x (s.center x), Inside (s.part x) p ∧
    Signed.cost l p + n * d ≤ radius h d

/-- Localizing information for one maximal connected free region. -/
structure Zone (G : SimpleGraph V) (s : Stage V) (S : Set V) (B : Finset ℕ) : Prop where
  ne : S.Nonempty
  sub : S ⊆ s.free
  area : Area G S
  closed : ∀ x ∈ S, ∀ y ∈ s.free, G.Adj x y → y ∈ S
  bag : ∀ x ∈ S, s.bag x = B

/-- Structural properties of a stage. The positive groups form
connected sets. In each free region the bag is a clique of such sets. -/
structure Frame (G : SimpleGraph V) (h : ℕ) (s : Stage V) : Prop where
  age : ∀ x, 0 < s.rank x → s.count < s.rank x
  width : ∀ x, (s.bag x).card ≤ h
  valid : ∀ x, ∀ i ∈ s.bag x, s.count < i
  same : ∀ x ∈ s.free, ∀ y ∈ s.free, G.Adj x y → s.bag x = s.bag y
  visible : ∀ x ∈ s.free, ∀ y, 0 < s.rank y → G.Adj x y → s.rank y ∈ s.bag x
  clique : ∀ x ∈ s.free, ∀ i ∈ s.bag x, ∀ j ∈ s.bag x, i ≠ j → s.touch G i j
  linked : ∀ i, 0 < i → Area G {x | s.rank x = i}

/-- The geometric invariants used by the routing proof. -/
structure Buffered (G : SimpleGraph V) (l : V → V → ℝ) (h : ℕ) (d : ℝ) (s : Stage V) :
    Prop extends Frame G h s where
  guard : ∀ i, 0 < i → ∀ x y (p : G.Walk x y), Inside (s.below i) p →
    Signed.cost l p ≤ d → s.accepts i y → i ∈ s.bag x
  reserve : ∀ x, 0 < s.rank x → ∀ B, s.front G x B →
    Reaches G l h d s x (older B (s.rank x)).card
  pack : ∀ x, 0 < s.rank x → ∃ I : Finset V, I.card ≤ packing h ∧
    ∀ y, s.rank y = s.rank x → ∀ p : G.Walk (s.center x) (s.center y),
      Inside (s.below (s.rank x)) p → Signed.cost l p ≤ 2 * radius h d + d → s.center y ∈ I

variable {s : Stage V} {B : Finset ℕ}

/-- A walk of free vertices starting in a zone stays in the zone. -/
theorem Zone.inside (Z : Zone G s S B) (hx : x ∈ S) {p : G.Walk x y}
    (hp : Inside s.free p) : Inside S p := by
  induction p with
  | nil => exact inside_nil G hx
  | cons e p ih =>
    have h : Inside s.free p := fun _ hz => hp _ (p.support_subset_support_cons e hz)
    exact (ih (Z.closed _ hx _ h.left e) h).cons e hx

theorem Frame.zone (H : Frame G h s) (hx : x ∈ s.free) :
    Zone G s (region G s.free x) (s.bag x) := by
  refine ⟨⟨x, region_self G hx⟩, region_sub _ _ _, region_area _ _ _,
    fun _ ha _ hb e => region_adj ha e hb, ?_⟩
  rintro y ⟨p, hp⟩
  clear hx
  induction p with
  | nil => rfl
  | cons e p ih =>
    have h : Inside s.free p := fun _ hz => hp _ (p.support_subset_support_cons e hz)
    exact (ih h).trans (H.same _ hp.left _ h.left e).symm

theorem Zone.age (Z : Zone G s S B) (F : Frame G h s) (hi : i ∈ B) : s.count < i := by
  obtain ⟨o, ho⟩ := Z.ne
  exact F.valid o i (by rwa [Z.bag _ ho])

theorem Zone.width (Z : Zone G s S B) (F : Frame G h s) : B.card ≤ h := by
  obtain ⟨o, ho⟩ := Z.ne
  rw [← Z.bag _ ho]
  exact F.width o

theorem Zone.edge (Z : Zone G s S B) (F : Frame G h s)
    (hx : x ∈ S) (hy : 0 < s.rank y) (e : G.Adj x y) : s.rank y ∈ B := by
  rw [← Z.bag _ hx]
  exact F.visible _ (Z.sub hx) _ hy e

theorem Zone.touch (Z : Zone G s S B) (F : Frame G h s) (hi : i ∈ B) (hj : j ∈ B)
    (hn : i ≠ j) : s.touch G i j := by
  obtain ⟨o, ho⟩ := Z.ne
  rw [← Z.bag _ ho] at hi hj
  exact F.clique _ (Z.sub ho) _ hi _ hj hn

#print axioms Zone.inside
#print axioms Frame.zone
#print axioms Zone.age
#print axioms Zone.width
#print axioms Zone.edge
#print axioms Zone.touch

end GNRS.Steiner
