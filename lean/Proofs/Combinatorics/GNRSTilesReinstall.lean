import Proofs.Combinatorics.GNRSTilesRevised

/-!
# A protected system on the revised bare rims

Reinstall all annuli after running the local surgery on the
enlarged surface. The support and excluded minor are unaffected.
The resulting active field at each new index uses the supplied
channel itself, including all its old paths and their labels.
-/

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph Disc Column Depth Depth.Surface Round Flat Steiner

universe u
variable {V : Type u} {G P E : SimpleGraph V} {L M N : List V}
  {S T Z K R C : Set V} {n d i j t : ℕ} {U : Channel P n d}
open Function
variable {q m : ℕ} {k l : Fin q} {f : Fin q → List V}
  {cell : Fin q → Set V} {net : Fin q → SimpleGraph V}
  {A : Surface S (Set.range f) m}
variable {r l₀ : Fin n → List V} {I : Set (Fin q)}
  {Y : Fin n → Set V} {H : Fin n → SimpleGraph V}
open Depth.Surface.System
variable {D : Surface S (Set.range (revise I f r)) m}
  {B : Surface T (Set.range (revise I f l₀)) m}
  {block : Fin n → Set V} {fresh : Fin n → SimpleGraph V}

namespace Retreat

variable (w : Retreat D B (incoming I n) (padded I Y) (padded I H))
  (sys : Surface.System G Z B (revise I cell block) (revise I net fresh))
  (clean : ∀ j, Disjoint (Y j) Z)

include w sys clean

theorem return_system (ok : Faithful G Z (revise I cell block) (revise I net fresh))
    (no : NoBiclique G Z t) (sup : Supported G (unionCells T (revise I cell block) ∪ Z))
    (real : ∀ j, H j ≤ G) :
    Surface.System G Z D (revise I cell (fun j => block j ∪ Y j))
      (revise I net (fun j => internal (fresh j) (block j) ⊔ H j)) ∧
    Faithful G Z (revise I cell (fun j => block j ∪ Y j))
      (revise I net (fun j => internal (fresh j) (block j) ⊔ H j)) ∧
    NoBiclique G Z t ∧
    Supported G (unionCells S (revise I cell (fun j => block j ∪ Y j)) ∪ Z) := by
  have b : ∀ k ∈ incoming I n, Disjoint (padded I Y k) Z := by
    rintro _ ⟨i,rfl⟩
    rw [entry]
    exact clean i
  have e : ∀ k ∈ incoming I n, padded I H k ≤ G := by
    rintro _ ⟨i,rfl⟩
    rw [entry]
    exact real i
  have s := w.system sys sup
  have h := w.faithful ok b e
  have m := w.supported sup
  rw [revised_cells,revised_graphs] at s h
  rw [revised_cells] at m
  exact ⟨s,h,no,m⟩

/-- The active ring at one new hole before indexing. -/
def block_active (w : Retreat D B (incoming I n) (padded I Y) (padded I H))
    (sys : Surface.System G Z B (revise I cell block) (revise I net fresh))
    (clean : ∀ j, Disjoint (Y j) Z) (j : Fin n)
    (conn : Biconnected (H j) (Y j)) {k : ℕ} {W : Channel (H j) k d}
    (cross : Crossing W (Y j) (nodes (l₀ j)) (nodes (r j))) :
    Active (internal (fresh j) (block j) ⊔ H j) (block j ∪ Y j) Z (r j) k d :=
  Active.install (fresh j) (by
    have a := w.ring _ (used (I := I) j)
    rwa [entry,entry,value,value] at a) conn cross (w.revised_meet sys j) (clean j)

/-- Name the inserted ring using the revised index array. -/
def new_active (w : Retreat D B (incoming I n) (padded I Y) (padded I H))
    (sys : Surface.System G Z B (revise I cell block) (revise I net fresh))
    (clean : ∀ j, Disjoint (Y j) Z) (j : Fin n)
    (conn : Biconnected (H j) (Y j)) {k : ℕ} {W : Channel (H j) k d}
    (cross : Crossing W (Y j) (nodes (l₀ j)) (nodes (r j))) :
    Active (revise I net (fun j => internal (fresh j) (block j) ⊔ H j) (placed I j))
      (revise I cell (fun j => block j ∪ Y j) (placed I j)) Z (revise I f r (placed I j)) k d :=
  (w.block_active sys clean j conn cross).rename (by rw [value]) (by rw [value]) (by rw [value])

#print axioms return_system
#print axioms block_active
#print axioms new_active

end Retreat
end GNRS.Tiles
