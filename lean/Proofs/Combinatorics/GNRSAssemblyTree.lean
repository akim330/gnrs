import Proofs.Combinatorics.GNRSHeightProperty
import Mathlib.Data.Set.Card

/-!
# Trees of pieces and the assembly target

Interfaces for §§7–8 of `Papers/gnrs-article.tex`. Number the bags of a
finite rooted tree in any parent-before-child order. In this numbering
running intersection says exactly that a vertex already seen when adding
a bag belongs to its parent. This formulation also allows repeated bags.
The graph on a bag is the piece *before* deletions. The metric and padding
in the conclusion refer to the final graph.
-/

noncomputable section
namespace GNRS.Assembly
open SimpleGraph Problem

universe u
variable {V : Type u} {G : SimpleGraph V} {n : ℕ}

/-- A tree decomposition with root zero and `n` other nodes. Iterating
the parent at a nonroot strictly decreases the index. The value of
`parent 0` is immaterial. -/
structure Decomposition (G : SimpleGraph V) (n : ℕ) where
  /-- Bags are allowed to overlap. -/
  bag : Fin (n+1) → Set V
  /-- Parent of each nonroot bag. -/
  parent : Fin (n+1) → Fin (n+1)
  earlier : ∀ i, i ≠ 0 → parent i < i
  running : ∀ {i j x}, j < i → x ∈ bag i → x ∈ bag j → x ∈ bag (parent i)
  cover : ∀ x, ∃ i, x ∈ bag i
  edge : ∀ {x y}, G.Adj x y → ∃ i, x ∈ bag i ∧ y ∈ bag i

/-- The station on the incoming tree edge. There is no edge at the root. -/
def Decomposition.input (T : Decomposition G n) (i : Fin (n+1)) : Set V :=
  if i = 0 then ∅ else T.bag i ∩ T.bag (T.parent i)

/-- Piece graphs on the actual bag subtypes. Every final edge is recorded
in at least one piece. The reverse implication is deliberately unnecessary,
so in particular a joining edge can disappear from the final graph. -/
structure Pieces (T : Decomposition G n) (k : ℕ) where
  /-- Graphs before the joining edges are deleted. -/
  piece : ∀ i, SimpleGraph (T.bag i)
  carries : ∀ {x y}, G.Adj x y → ∃ i, ∃ hx : x ∈ T.bag i, ∃ hy : y ∈ T.bag i,
    (piece i).Adj ⟨x,hx⟩ ⟨y,hy⟩
  meets : ∀ i, i ≠ 0 → (T.input i).Nonempty
  small : ∀ i, (T.input i).ncard ≤ k
  /-- Each joining set is a clique on both sides. -/
  clique : ∀ i, i ≠ 0 → ∀ j, j = i ∨ j = T.parent i →
    ∀ x y : T.bag j, x.val ∈ T.input i → y.val ∈ T.input i → x ≠ y → (piece j).Adj x y

/-- Each piece chooses its own exceptional set. `Componentwise` quantifies
over *all* positive symmetric weights on each remaining component, so new
weights can be chosen after receiving the incoming trace. -/
def Pieces.Cores {T : Decomposition G n} {k : ℕ} (P : Pieces T k) (b : ℕ) (β : ℝ) : Prop :=
  ∀ i, ∃ Z : Set (T.bag i), Z.ncard ≤ b ∧ Componentwise ((P.piece i).induce Zᶜ) β

/-- Equation `eq:padding`. One finite distribution at each positive scale
works at every center. Equal labels describe a part of weak diameter at
most the scale. A good set of rows must pad the whole closed ball. -/
def Padding (d : V → V → ℝ) (α π : ℝ) : Prop :=
  ∀ R : ℝ, 0 < R → ∃ (Ω : Type) (_ : Fintype Ω) (w : Ω → ℝ) (label : Ω → V → V),
    (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
    (∀ i x y, label i x = label i y → d x y ≤ R) ∧
    ∀ x, ∃ good : Finset Ω, π ≤ ∑ i ∈ good, w i ∧
      ∀ i ∈ good, ∀ y, d x y ≤ α * R → label i y = label i x

/-- The prescribed-height conclusion at the particular metric for which
padding is given. The same law must work for every pair. -/
def HeightLaw (d : V → V → ℝ) (h : V → ℝ) (c : ℝ) : Prop :=
  ∃ L : Law V, (∀ x y, L.oneMass x - L.oneMass y = h x - h y) ∧
    ∀ x y, c * d x y ≤ L.cost x y ∧ L.cost x y ≤ d x y

/-- The target `thm:assembly`. The factor is chosen before the host,
the decomposition (including its size), the weighting and the height.
The padding hypothesis concerns only the supplied weighting. -/
def AssemblyTheorem : Prop :=
  ∀ (k b : ℕ) (β α π : ℝ), 0 < β → 0 < α → α ≤ 1/8 → 0 < π →
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧
      ∀ (V : Type u) [Fintype V] (G : SimpleGraph V), G.Connected →
      ∀ (n : ℕ) (T : Decomposition G n) (P : Pieces T k), P.Cores b β →
      ∀ l, Lengths G l → Padding (distance G l) α π →
      ∀ h : V → ℝ, (∀ x y, |h x - h y| ≤ distance G l x y) →
        HeightLaw (distance G l) h c

#print axioms Decomposition
#print axioms Decomposition.input
#print axioms Pieces
#print axioms Pieces.Cores
#print axioms Padding
#print axioms HeightLaw
#print axioms AssemblyTheorem

end GNRS.Assembly
