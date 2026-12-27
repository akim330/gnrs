import Proofs.Combinatorics.GNRSTilesCuts

/-!
# Applying a channel cut at one specified index

The new society uses the active cell intersected with the halo
society. Passive cells retain their complete vertex and graph data.
Only genuine graph edges away from the apex set can occur in the
new active cell. The ambient graph and the excluded minor remain
unchanged.
-/

noncomputable section
open scoped Classical
namespace GNRS
open SimpleGraph Disc Column Depth Depth.Surface Round Flat Tiles

universe u
variable {V : Type u} [Fintype V] {G P E : SimpleGraph V} {L M N : List V}
  {S T Z K R : Set V} {D : Rotation P}
  {n d i j : ℕ} {U : Channel P n d}

namespace Depth.Surface.System
open Function

variable {q m t : ℕ} {k : Fin q} {f : Fin q → List V}
  {cell : Fin q → Set V} {net : Fin q → SimpleGraph V}
  {A : Surface S (Set.range f) m}

variable (a : System G Z A cell net) (ok : Faithful G Z cell net) (no : NoBiclique G Z t)
include a ok no

omit [Fintype V] in
/-- Restoring a genuine active edge is harmless even if the old
society omitted it. -/
theorem slide_genuine {T' : Set V} {H : SimpleGraph V}
    (b : Collar (net k) (cell k) (f k) H T N E T')
    (real : ∀ x ∈ T', ∀ y ∈ T', E.Adj x y → G.Adj x y ∧ x ∉ Z ∧ y ∉ Z) :
    ∃ B : Surface (S ∪ T) (Set.range (update f k N)) m,
      System G Z B (update cell k T') (update net k E) ∧
      Faithful G Z (update cell k T') (update net k E) ∧ NoBiclique G Z t ∧
      ∀ x y, B.Edge x y ↔ A.Edge x y ∨ H.Adj x y := by
  obtain ⟨B,sys,edges⟩ := a.slide b
  refine ⟨B,sys,?_,no,edges⟩
  intro l
  by_cases eq : l = k
  · subst l
    rw [update_self,update_self]
    exact real
  rw [update_of_ne eq,update_of_ne eq]
  exact ok l

/-- Absorb the core between the old active rim and the chosen cut. -/
theorem slide_halo (h : Halo G Z K R D N) (conn : Biconnected P K)
    (ring : Tiles.Ring (h.sheet conn).graph h.core N (f k)) (sub : K ⊆ cell k) :
    ∃ B : Surface (S ∪ h.core) (Set.range (update f k N)) m,
      System G Z B (update cell k (cell k ∩ h.society)) (update net k h.rest) ∧
      Faithful G Z (update cell k (cell k ∩ h.society)) (update net k h.rest) ∧
      NoBiclique G Z t ∧ ∀ x y, B.Edge x y ↔ A.Edge x y ∨ (h.sheet conn).graph.Adj x y :=
  a.slide_genuine ok no (h.collar conn ring sub (ok k)) (fun _ _ _ _ e => h.rest_real _ _ e)

#print axioms slide_genuine
#print axioms slide_halo

end Depth.Surface.System
end GNRS
