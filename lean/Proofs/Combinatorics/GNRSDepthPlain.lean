import Proofs.Combinatorics.GNRSDepthPole

/-!
# A connected cellular graph with no supplied vortices

A single repurposed vertex works whenever the graph has a real
edge. The pole count is one and the bag size bound is two, even
at a vertex of arbitrarily large degree.
-/

noncomputable section
open scoped Classical
namespace GNRS.Depth
open SimpleGraph Vortex

universe u
variable {V : Type u}

namespace Plain
variable {G : SimpleGraph V} {r g p w m : ℕ}


variable {o : V} {D : FlagMap G (Fin r)}

/-- Host graph with a nonempty star. -/
def Marks.core (A : Marks D o) (conn : G.Connected) (h : (G.neighborSet o).Nonempty)
    (le : m ≤ g) (eq : Nat.card V + Nat.card (D.faces ∅) + m = G.edgeSet.ncard + 2)
    (size : 2 ≤ w) : Core G g p w where
  connected := conn
  F := G
  Y := rest o
  T := G.neighborSet o
  q := 1
  π := index
  parts := parts G o h
  poles := le_max_left _ _
  r := r
  D := relabel D (forget G o).symm
  genus := m
  genus_le := le
  euler := euler D (forget G o).symm eq
  flag := A.flag
  pole t := by
    apply (forget G o).injective
    exact ((forget G o).apply_symm_apply _).trans (A.start t)
  base t := by
    apply (forget G o).injective
    exact ((forget G o).apply_symm_apply _).trans (A.finish t)
  bag := bag
  small t := (small t).trans size
  site := site
  occurs := occurs (D.old A.flag) (A.connected h)
  extra := extra

/-- A genuine edge supplies the dummy pole without any change
of host or cellular genus. -/
theorem of_edge (D : FlagMap G (Fin r)) (conn : G.Connected) {x y : V} (e : G.Adj x y)
    (le : m ≤ g) (eq : Nat.card V + Nat.card (D.faces ∅) + m = G.edgeSet.ncard + 2)
    (size : 2 ≤ w) : Nonempty (Core G g p w) := by
  obtain ⟨A⟩ := marks D x
  exact ⟨A.core conn ⟨y,e⟩ le eq size⟩

/-- A whole host is a witness for each of its components. -/
theorem completed_of_core [Finite V] (h : Nonempty (Core G g p w)) :
    Completed g p w G := fun _ =>
  ⟨V,Fintype.ofFinite _,G,h,Subtype.val,Subtype.val_injective,fun _ _ e => e⟩

#print axioms Marks.core
#print axioms of_edge
#print axioms completed_of_core

end Plain
end GNRS.Depth
