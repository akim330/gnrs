import Proofs.Combinatorics.GNRSDepth
import Proofs.Combinatorics.GNRSDepthRelabel
import Proofs.Combinatorics.GNRSStructureAdmissible

/-!
# Incidence data for a cellular patch with ordered vortices

All graphs here have the original ambient vertex type. The base
only uses its edges on the ordinary vertex set. Each pole supplies
a nonempty ordered perimeter, with all its spokes in a capped flag
map. The auxiliary graph may be connected through the poles. Empty
perimeters are discarded. A dummy one-point perimeter is permitted
when there are no genuine vortices.
-/

noncomputable section
open scoped Classical
namespace GNRS.Depth
open SimpleGraph Vortex

universe u
variable {V : Type u}

variable {G : SimpleGraph V} {a g p k : ℕ}


/-- Base graph and the cyclic spoke orders, each cut open at a
specified site. A single vertex cannot belong to two perimeters. -/
structure Cap (V : Type u) (g p : ℕ) where
  F : SimpleGraph V
  Y : Set V
  T : Set V
  inside : T ⊆ Y
  q : ℕ
  poles : q ≤ max 1 p
  π : T → Fin q
  n : Fin q → ℕ
  positive : ∀ i, 0 < n i
  site : ∀ i, Fin (n i) → T
  owner : ∀ i j, π (site i j) = i
  exactSite : ∀ t, ∃! j, site (π t) j = t
  connected : (auxiliary F Y T π).Connected
  r : ℕ
  D : FlagMap (auxiliary F Y T π) (Fin r)
  genus : ℕ
  genus_le : genus ≤ g
  euler : Nat.card (Y ⊕ Fin q) + Nat.card (D.faces ∅) + genus =
    (auxiliary F Y T π).edgeSet.ncard + 2
  flag : T → Fin r
  pole : ∀ t, D.tail (flag t) = .inr (π t)
  base : ∀ t, D.tail (D.a (flag t)) = .inl ⟨t,inside t.property⟩
  follow : ∀ i (j l : Fin (n i)), j.val + 1 = l.val → (D.old flag).Adj (site i j) (site i l)

/-- Ordinary vertex set before trimming any of the vortices. -/
def unionCells {q : ℕ} (Y : Set V) (cell : Fin q → Set V) :=
  Y ∪ {x | ∃ i, x ∈ cell i}

/-- A bounded-depth vortex is supplied only as a rimmed graph.
The apices need no restrictions on incident edges. A residual hole
can contain an arbitrary graph, but its non-apex boundary must be
a clique of size at most three in the base. -/
structure Patch (G : SimpleGraph V) (a g p k : ℕ) extends Cap V g p where
  Z : Set V
  apices : Z.ncard ≤ a
  cell : Fin q → Set V
  vortex : Fin q → SimpleGraph V
  disjoint : ∀ i j, i ≠ j → Disjoint (cell i) (cell j)
  ports : ∀ i j, (site i j : V) ∈ cell i
  meets : ∀ i x, x ∈ cell i → x ∈ Y → ∃ j, (site i j : V) = x
  depth : ∀ i, Bounded (vortex i) (fun j => (site i j : V)) k
  edges : ∀ x ∈ unionCells Y cell \ Z, ∀ y ∈ unionCells Y cell \ Z, G.Adj x y →
    (x ∈ Y ∧ y ∈ Y ∧ F.Adj x y) ∨ ∃ i, x ∈ cell i ∧ y ∈ cell i ∧ (vortex i).Adj x y
  holes : ∀ C, Structure.Flap G Set.univ (unionCells Y cell ∪ Z) C →
    let S := Structure.rim G (unionCells Y cell) C \ Z
    S ⊆ Y ∧ S.ncard ≤ 3 ∧ F.IsClique S

#print axioms Cap
#print axioms unionCells
#print axioms Patch

end GNRS.Depth
