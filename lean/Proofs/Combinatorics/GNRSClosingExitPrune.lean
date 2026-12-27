import Proofs.Combinatorics.GNRSClosingExitCells
import Proofs.Combinatorics.GNRSPartingInside
import Proofs.Combinatorics.GNRSLiftNormal

/-!
# Deleting one more set from each cell

From each cell a set Y j strictly inside row r of its channel is
deleted. The first r rows are dropped, so the closed part of the ring
that remains is untouched. The result is again a pair of cells of the
twin state, with the same columns.
-/

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph Disc Column Depth Depth.Surface Round Flat Steiner Bend Strip

universe u
variable {V : Type u} [Fintype V]
variable {E : SimpleGraph V} {T Z S : Set V} {q m n d : ℕ} {f : Fin q → List V} {i : Fin q}
  {a : Active E T Z (f i) n d} {A : Surface S (Set.range f) m}
  {D : Column.Rotation a.P} {c e : ℕ}
  {h : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel c).rim}
  {g : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel e).rim}
  {W K : Set V} {ℓ n₁ d₁ : ℕ}
  {tw : Twin a A h g W K ℓ n₁ d₁} {X : Set V} {n₂ d₂ : ℕ}

namespace Rooms

/-- A cut at row r in both cells, and a set strictly inside each cut. -/
structure Prune (v : Rooms tw X n₂ d₂) (r : ℕ) (Y : Fin 2 → Set V) where
  D : ∀ j, Column.Rotation (v.act j).P
  cuts : ∀ j, (v.act j).Cuts (D j)
  l : ∀ j, Halo (internal tw.E₂ (v.C j)) (Z ∪ W ∪ X) (v.act j).K (nodes (v.act j).L) (D j)
    ((v.act j).U.wheel r).rim
  side : ∀ j, Oriented (v.act j).U r (l j)
  sub : ∀ j, Y j ⊆ v.C j ∩ (l j).coreᶜ

variable {v : Rooms tw X n₂ d₂} {r p : ℕ} {Y : Fin 2 → Set V}

namespace Prune
variable (u : Prune v r Y)
include u

theorem cell (j : Fin 2) : Y j ⊆ v.C j := fun _ m => (u.sub j m).1

/-- The set deleted from one cell misses the other cell. -/
theorem other {j k : Fin 2} (ne : j ≠ k) : Disjoint (v.C j) (Y k) :=
  (v.rooms_apart ne).mono_right (u.cell k)

/-- Both sets together, seen from the closed part of one ring. -/
theorem core_off (j : Fin 2) : Disjoint (u.l j).core (Z ∪ W ∪ (X ∪ (Y 0 ∪ Y 1))) := by
  have own (k : Fin 2) : Disjoint (u.l j).core (Y k) := by
    by_cases eq : j = k
    · subst eq
      exact Set.disjoint_right.mpr fun _ m => (u.sub j m).2
    exact (u.other eq).mono_left fun _ m => (v.act j).sub m.1
  have old := (v.act j).casing.clean.mono_left (show (u.l j).core ⊆ (v.act j).K from fun _ m => m.1)
  rw [← Set.union_assoc]
  exact Set.disjoint_union_right.mpr
    ⟨old,Set.disjoint_union_right.mpr ⟨own 0,own 1⟩⟩

theorem cropped (hr : 1 ≤ r) (hp : 1 ≤ p) (room : ∀ j, r+p < v.deep j) (wide : 4 ≤ n₂)
    (j : Fin 2) : ∃ a' : Active tw.E₂ (v.C j \ Y j) (Z ∪ W ∪ (X ∪ (Y 0 ∪ Y 1))) (tw.r j)
      (v.cols j) p, (v.act j).Cropped (u.l j) a' id := by
  have hm := wide.trans (v.many j)
  refine (v.act j).crop (u.cuts j) (u.side j) hr hp (room j).le hm
    ⟨_,Active.zero_clock (by omega)⟩ ?_ Set.sdiff_subset ?_ (u.core_off j) fun _ _ _ _ => Iff.rfl
  · exact fun x m => ⟨(v.act j).sub m.1,fun y => (u.sub j y).2 m⟩
  exact Set.union_subset_union_right _ Set.subset_union_left

/-- The columns from row r on miss both deleted sets. -/
theorem clear (ed : e ≤ d) (hr : 1 ≤ r) (room : ∀ j, r < v.deep j) (j k : Fin 2)
    (x : Fin (v.cols j)) :
    Disjoint (Y k) (a.U.privatePath (v.base j+r) e (tw.col j (v.pick j x))) := by
  by_cases eq : j = k
  · subst eq
    exact (((v.place j).tail r hr (room j) _ _ (u.side j) x).mono_right (u.sub j)).symm
  refine ((v.column_miss ed (by have := room j; omega) eq x).mono ?_ (u.cell k)).symm
  exact private_mono a.U (by omega) _

/-- The two smaller cells. -/
def result (ed : e ≤ d) (hr : 1 ≤ r) (hp : 1 ≤ p) (room : ∀ j, r+p < v.deep j)
    (wide : 4 ≤ n₂) : Rooms tw (X ∪ (Y 0 ∪ Y 1)) n₂ p where
  paid := Set.union_subset v.paid (Set.union_subset
    (fun _ m => (v.sub 0 (u.cell 0 m)).1) fun _ m => (v.sub 1 (u.cell 1 m)).1)
  off j := by
    refine Set.disjoint_union_left.mpr ⟨v.off j,?_⟩
    have b := (u.cropped hr hp room wide j).choose
    exact ((b.casing.clean.mono_left b.bare).mono_right
      (Set.subset_union_right.trans Set.subset_union_right)).symm
  C j := v.C j \ Y j
  sub j := by
    rintro x ⟨m,no⟩
    refine ⟨(v.sub j m).1,?_⟩
    have other (k : Fin 2) (hk : x ∈ Y k) : False := by
      by_cases eq : j = k
      · exact no (eq ▸ hk)
      exact Set.disjoint_left.mp (u.other eq) m hk
    rintro (b | b | b)
    · exact (v.sub j m).2 b
    · exact other 0 b
    exact other 1 b
  apart := v.apart.mono Set.sdiff_subset Set.sdiff_subset
  cover := by
    intro x m
    by_cases h₀ : x ∈ Y 0
    · exact .inr (.inr (.inr (.inl h₀)))
    by_cases h₁ : x ∈ Y 1
    · exact .inr (.inr (.inr (.inr h₁)))
    rcases v.cover m with (b | b) | b | b
    · exact .inl (.inl ⟨b,h₀⟩)
    · exact .inl (.inr ⟨b,h₁⟩)
    · exact .inr (.inl b)
    exact .inr (.inr (.inl b))
  cut x hx y hy := v.cut x hx.1 y hy.1
  cols := v.cols
  deep _ := p
  act j := (u.cropped hr hp room wide j).choose
  many := v.many
  depth _ := le_rfl
  pick := v.pick
  inc := v.inc
  base j := v.base j + r
  later j := (v.later j).trans (Nat.le_add_right _ _)
  inner j := by have := v.inner j; have := room j; omega
  place j := ((v.place j).crop (u.cuts j) (u.side j) hr (room j)
    (u.cropped hr hp room wide j).choose_spec (v.place j).order Set.sdiff_subset
    (fun _ _ _ _ => Iff.rfl) (v.blocks j)).1
  blocks j := ((v.place j).crop (u.cuts j) (u.side j) hr (room j)
    (u.cropped hr hp room wide j).choose_spec (v.place j).order Set.sdiff_subset
    (fun _ _ _ _ => Iff.rfl) (v.blocks j)).2
  clear j x := by
    have less : ∀ k, r < v.deep k := fun k => by have := room k; omega
    have mono := private_mono a.U (show v.base j+r ≤ v.base j+r+1 by omega)
      (e := e) (tw.col j (v.pick j x))
    refine Set.disjoint_union_left.mpr ⟨(v.clear j x).mono_right
      (private_mono a.U (by omega) _),Set.disjoint_union_left.mpr ⟨?_,?_⟩⟩
    · exact (u.clear ed hr less j 0 x).mono_right mono
    exact (u.clear ed hr less j 1 x).mono_right mono

end Prune
end Rooms

#print axioms Rooms.Prune.cropped
#print axioms Rooms.Prune.clear
#print axioms Rooms.Prune.result
end GNRS.Tiles
