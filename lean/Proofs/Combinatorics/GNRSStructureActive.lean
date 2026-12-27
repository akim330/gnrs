module

public import Proofs.Combinatorics.GNRSStructureCrowded
public import Proofs.Combinatorics.GNRSCylinderInitial

/-!
# One active cell suffices for the unweighted structure theorem

This uses the biconnected support retained by the wall compression.
The single bare disk has no handles and no crosscaps. Its edge
complement contains a channel of any prescribed depth, without
increasing either the exceptional set or the biclique parameter.
-/

@[expose] public section

noncomputable section
open scoped Classical
namespace GNRS.Structure
open SimpleGraph Set Flat Depth Depth.Surface

universe u

theorem of_active {t a g p k N d : ℕ}
    (cost : Layout.exceptions t ≤ a) (big : 4 ≤ k)
    (construct : ∀ {V : Type u} [Fintype V] {G : SimpleGraph V} {Z S : Set V}
      {L : Fin 1 → List V} {A : Surface S (range L) (0+1)}
      {cell : Fin 1 → Set V} {E : Fin 1 → SimpleGraph V} {n : ℕ},
      N ≤ n → Z.ncard ≤ Layout.exceptions t → NoBiclique G Z t →
      System G Z A cell E → Faithful G Z cell E → Disjoint S Z →
      Column.Supported G (unionCells S cell ∪ Z) →
      (∀ i, Tiles.Active (E i) (cell i) Z (L i) n d) →
      Central G S a g p (8*k+10)) :
    Problem.StructureAt.{u} t := by
  apply of_crowded_biconnected (N := N) (d := 2 + (d+1) + 1) (g := g) (p := p) cost big
  intro V _ G P Z K R D₀ n U size apex ex nest conn _
  obtain ⟨h,o⟩ := nest.orient (2 + (d+1)) (by omega) (by omega)
  obtain ⟨l,v⟩ := nest.orient 2 (by omega) (by omega)
  obtain ⟨w⟩ := o.active nest v conn (by decide) (q := d) rfl (by omega)
  obtain ⟨A,sys,faith,sup⟩ := h.initial conn
  have clean := h.flat.clean.mono_left (show h.core ⊆ K from fun x m => m.1)
  have z := construct size apex ex sys faith clean sup (fun _ => w)
  exact ⟨_,Nat.le_succ _,z.restrict fun _ m => h.rim m⟩

end GNRS.Structure
