module

public import Proofs.Combinatorics.GNRSCylinderQuiet
public import Proofs.Combinatorics.GNRSFlatTheorem
public import Proofs.Combinatorics.GNRSGridTheorem
public import Proofs.Combinatorics.GNRSStructureGlobal
public import Proofs.Combinatorics.GNRSTilesInitial

/-!
# The order of choices in the crowded case

Choose the cost of a central piece before the orders of the
well-linked set and both grids. In the only case needing more
work one can now work on the compressed graph, with arbitrarily
many columns and a prescribed depth. No control hypothesis, minor
model, or external demand set enters that case.
-/

@[expose] public section

noncomputable section
open scoped Classical
namespace GNRS.Structure
open SimpleGraph Set Flat Depth

universe u

/-- A uniform threshold suffices even when only one interior
level of the collar can ultimately be retained. All exceptional
costs are included in a, including the initial flat wall cost. -/
theorem of_crowded_biconnected {t a g p k N d : ℕ}
    (cost : Layout.exceptions t ≤ a) (big : 4 ≤ k)
    (construct : ∀ {V : Type u} [Fintype V] {G P : SimpleGraph V} {Z K R : Set V}
      {D₀ : Column.Rotation P} {n : ℕ} {U : Channel P n d},
      N ≤ n → Z.ncard ≤ Layout.exceptions t → Surface.NoBiclique G Z t →
      Nest G Z K R D₀ U → Tiles.Biconnected P K →
      Crowded G Z K R D₀ U k → Retains G U a g p k) :
    Problem.StructureAt.{u} t := by
  let q := a + (16*k+19)
  let r := q+1
  let n := max N (max 4 (max (d+2) r))
  have nr : r ≤ n := by unfold n; omega
  have deep : d+2 ≤ n := by unfold n; omega
  obtain ⟨R,wall⟩ := at_size.{u} t r n (by unfold n; omega) nr
  obtain ⟨m,grid⟩ := Grid.controlled_at_size.{u} r (max R (6*r))
    (Nat.succ_pos _) (le_max_right _ _)
  apply from_local (q := q) (a := a) (g := g) (p := p) (w := 16*k+20)
    (m := max m (2*r))
  intro V _ G X _ avoid linked size
  obtain ⟨M,old⟩ := grid linked ((le_max_left _ _).trans size)
  obtain ⟨Z,D,_,f,apex,disk,L,c,track⟩ := wall avoid (le_max_left _ _) M old
  obtain ⟨H,P,K,T,D₀,U,compression,ex,nest,conn,_,rows⟩ :=
    disk.protected_biconnected c (apex.trans cost) avoid deep
  have keep : Retains H U a g p k := by
    by_cases h : Crowded H Z K (Set.range f) D₀ U k
    · exact construct (le_max_left _ _) apex ex nest conn h
    exact quiet_level (apex.trans cost) big h
  exact keep.local_piece linked track compression rows (Nat.lt_succ_self q)
    ((le_max_right _ _).trans size)

/-- Variant when the construction does not need biconnectivity. -/
theorem of_crowded {t a g p k N d : ℕ}
    (cost : Layout.exceptions t ≤ a) (big : 4 ≤ k)
    (construct : ∀ {V : Type u} [Fintype V] {G P : SimpleGraph V} {Z K R : Set V}
      {D₀ : Column.Rotation P} {n : ℕ} {U : Channel P n d},
      N ≤ n → Z.ncard ≤ Layout.exceptions t → Surface.NoBiclique G Z t →
      Nest G Z K R D₀ U → Crowded G Z K R D₀ U k → Retains G U a g p k) :
    Problem.StructureAt.{u} t := by
  apply of_crowded_biconnected (N := N) (d := d) (g := g) (p := p) cost big
  intro V _ G P Z K R D₀ n U size apex ex nest _ busy
  exact construct size apex ex nest busy

end GNRS.Structure
