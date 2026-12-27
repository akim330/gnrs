module

public import Proofs.Combinatorics.GNRSCylinderRungs

/-!
# Realizing an entire cylindrical grid by circuits and paths

The real paths inside the cells are chosen independently. Their
compatibility at a shared layer follows from the separation
theorem, so the same width and all the requested rows survive.
-/

@[expose] public section

noncomputable section
open scoped Classical
namespace GNRS.Flat
open SimpleGraph Disc Set List

variable {V : Type*} {n p d : ℕ} {G H : SimpleGraph V} {D K S C A B T : Set V}
  {f : Fin p → V} {x y z a b c : V} {i j k : Fin n} {r s : ℕ}

namespace Drum

variable {M : Drum H K f n d} {W U : Wheel H n} {t : ℕ}
variable {L O : List V} {Q : Wheel H n}
variable [Fintype V] {q : ℕ}

theorem channel (M : Drum H K f n d) (D : Column.Rotation H) (wide : 4 ≤ n)
    (room : q+1 ≤ d) : ∃ U : Channel H n q, M.Follows q U := by
  have rings (r : ℕ) : ∃ W, r ≤ q → M.Traces r W := by
    by_cases h : r ≤ q
    · obtain ⟨W,m⟩ := M.trace wide (show r < d by omega)
      exact ⟨W,fun _ => m⟩
    obtain ⟨W,_⟩ := M.trace wide (show 0 < d by omega)
    exact ⟨W,fun t => (h t).elim⟩
  choose wheel mark using rings
  have pick (r : ℕ) (j : Fin n) :
      ∃ x y L, r < q → M.Cord (wheel r) (wheel (r+1)) r j x y L := by
    by_cases h : r < q
    · obtain ⟨x,y,L,u⟩ := (mark r h.le).cord (mark (r+1) h) (by omega) j
      exact ⟨x,y,L,fun _ => u⟩
    exact ⟨(wheel r).start j,(wheel r).stop j,[],fun m => (h m).elim⟩
  choose x y mid paths using pick
  have off (r : ℕ) (h : r < q) (j) (s) (b : s ≤ q) :
      Disjoint (nodes (mid r j)) (nodes (wheel s).rim) := by
    by_cases e : s = r
    · subst s
      exact (paths r j h).away
    by_cases a : s = r+1
    · subst s
      exact (paths r j h).clear
    exact (paths r j h).free (mark s b) (by omega) (by omega) e a
  have next (r) (b : r+1 < q) (i j) :
      Disjoint (nodes (mid r i)) (nodes (mid (r+1) j)) :=
    (paths r i (by omega)).consecutive D (mark _ (by omega)) (mark _ (by omega))
      (mark _ (by omega)) (by omega) (paths _ j b)
  have diff (r) (hr : r < q) (s) (hs : s < q) (i j : Fin n) (ne : r ≠ s ∨ i ≠ j) :
      Disjoint (nodes (mid r i)) (nodes (mid s j)) := by
    by_cases a : r+1 = s
    · subst s
      exact next r hs i j
    by_cases b : s+1 = r
    · subst r
      exact (next s hr j i).symm
    exact (paths r i hr).separate (paths s j hs) (by omega) (by omega) (by omega)
  exact ⟨⟨wheel,x,y,mid,fun r a s b =>
    (mark r a).disjoint (mark s b) (by omega) (by omega),
    fun r h j => (paths r j h).first,fun r h j => (paths r j h).last,
    fun r h j => (paths r j h).path,off,diff⟩,room,mark,fun r h j => paths r j h⟩


end Drum
end GNRS.Flat
