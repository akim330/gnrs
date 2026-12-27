import Proofs.Combinatorics.GNRSGridTarget

/-!
# Flat disk target for the unweighted structure theorem

The input is a square grid minor tracking the prescribed well-linked
set. We ask for a disk with no cross and many concentric cycles and
radial paths, recorded by a cylindrical grid minor. Its large side
must remain the large side for the original low-order separations.
This is a qualitative flat wall task. No embedding of the disk,
subdivision of a specific elementary wall or quantitative growth
rate is required in the output.
-/

noncomputable section
namespace GNRS.Flat
open SimpleGraph

universe u
variable {V : Type u} {G H : SimpleGraph V} {n p : ℕ}

/-- Disjoint connected sets cannot link alternating pairs of ports.
Taking the least index first allows any cut in the cyclic order. -/
def NoCross (G : SimpleGraph V) (D : Set V) (ports : Fin p → V) : Prop :=
  ∀ i j k l, i < j → j < k → k < l → ∀ P Q : Set V, P ⊆ D → Q ⊆ D →
    (G.induce P).Connected → (G.induce Q).Connected → Disjoint P Q →
    ports i ∈ P → ports k ∈ P → ports j ∈ Q → ports l ∈ Q → False

/-- Judge the location of the new model using separations of the
original graph, before deletion of any exceptional vertices. -/
def Tracks (G : SimpleGraph V) (M : Grid.Model H n) (X : Set V) (r : ℕ) : Prop :=
  ∀ A B, Grid.Separation G A B → (A ∩ B).ncard < r → (X ∩ A).ncard ≤ (A ∩ B).ncard →
    ∃ i j : Fin n, (∀ t, M.branch (i,t) ⊆ B \ A) ∧ (∀ t, M.branch (t,j) ⊆ B \ A)

/-- A separation with a specified order on the vertices of contact.
Edges between ports can be assigned to the exterior. The graph H
need only represent the disk, and the cross test uses its edges. -/
structure Disk (G : SimpleGraph V) (Z D : Set V) (ports : Fin p → V)
    (H : SimpleGraph V) : Prop where
  distinct : Function.Injective ports
  inside : ∀ i, ports i ∈ D
  clean : Disjoint D Z
  sub : H ≤ G
  closed : ∀ x ∈ D, x ∉ Set.range ports → ∀ y ∉ Z, G.Adj x y → y ∈ D ∧ H.Adj x y
  plane : NoCross H D ports

/-- A cylindrical grid minor. The first coordinate counts layers
from the outside, the second counts columns around the disk. -/
structure Cylinder (D : Set V) (ports : Fin p → V) (M : Grid.Model H n) : Prop where
  size : 4 ≤ n
  inside : ∀ z, M.branch z ⊆ D
  wrap : ∀ i j k : Fin n, j.val = 0 → k.val + 1 = n →
    ∃ x ∈ M.branch (i,k), ∃ y ∈ M.branch (i,j), H.Adj x y
  order : ∃ f : Fin n → Fin p, StrictMono f ∧
    ∀ i : Fin n, i.val = 0 → ∀ j, ports (f j) ∈ M.branch (i,j)
  deep : ∀ i j : Fin n, 0 < i.val → Disjoint (M.branch (i,j)) (Set.range ports)

/-- A uniform bound on the exceptions comes before the requested
cylinder size. The input grid can be as large as needed. We use the
branch-set convention throughout and allow arbitrary subgraph edges
to be deleted when taking the grid model. -/
def Extraction : Prop :=
  ∀ t : ℕ, ∃ a : ℕ, ∀ r : ℕ, 0 < r → ∃ R ≥ r,
    ∀ {V : Type u} [Fintype V] {G : SimpleGraph V} {X : Set V},
      G.Connected → ¬ Problem.Minor (⊤ : SimpleGraph (Fin t)) G →
      Grid.WellLinked G X → 3*R ≤ X.ncard →
      ∀ {m : ℕ}, R ≤ m → ∀ M : Grid.Model G m, M.Tracks X R →
      ∃ (Z D : Set V) (p : ℕ) (ports : Fin p → V) (H : SimpleGraph V),
        Z.ncard ≤ a ∧ Disk G Z D ports H ∧
          ∃ n ≥ r, ∃ N : Grid.Model H n, Cylinder D ports N ∧ Tracks G N X r

#print axioms NoCross
#print axioms Tracks
#print axioms Disk
#print axioms Cylinder
#print axioms Extraction

end GNRS.Flat
