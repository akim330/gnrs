import Proofs.Combinatorics.GNRSTilesRetreatSystem

/-!
# Returning a single collar

At one index the general update reduces to two ordinary function
updates. These equalities allow direct reuse of the slide output.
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

namespace Retreat

theorem one_cells : cells {k} (fun _ => K) cell = update cell k (cell k ∪ K) := by
  funext l
  by_cases e : l = k
  · subst l
    simp [cells]
  simp [cells,e]

theorem one_graph :
    graphs {k} (fun _ => P) cell net = update net k (internal (net k) (cell k) ⊔ P) := by
  funext l
  by_cases e : l = k
  · subst l
    simp [graphs]
  simp [graphs,e]

variable {B : Surface (S ∪ K) (Set.range (update f k L)) m}
  (o : Perimeters f) (ring : Ring P K L (f k)) (meet : S ∩ K = nodes (f k))
  (edges : ∀ x y, B.Edge x y → A.Edge x y ∨ P.Adj x y)
include o ring meet edges

theorem singleton : Retreat A B {k} (fun _ => K) (fun _ => P) := by
  refine ⟨o,by simp,?_,?_,?_,?_,?_⟩
  · exact fun _ h => update_of_ne (by simpa using h) _ _
  · rintro _ rfl
    exact meet
  · rintro _ rfl _ rfl ne
    exact (ne rfl).elim
  · rintro _ rfl
    rw [update_self]
    exact ring
  intro x y e
  exact (edges x y e).imp_right (fun a => ⟨k,rfl,a⟩)

theorem single (sys : Surface.System G Z B cell net) (ok : Faithful G Z cell net)
    (sup : Supported G (unionCells (S ∪ K) cell ∪ Z)) (clean : Disjoint K Z)
    (real : P ≤ G) :
    Surface.System G Z A (update cell k (cell k ∪ K))
      (update net k (internal (net k) (cell k) ⊔ P)) ∧
    Faithful G Z (update cell k (cell k ∪ K)) (update net k (internal (net k) (cell k) ⊔ P)) ∧
    Supported G (unionCells S (update cell k (cell k ∪ K)) ∪ Z) ∧
    cell k ∩ K = nodes L := by
  have r := singleton o ring meet edges
  have s := r.system sys sup
  have u := r.faithful ok (fun _ _ => clean) (fun _ _ => real)
  have v := r.supported sup
  have w := r.common sys (Set.mem_singleton k)
  rw [one_cells,one_graph] at s u
  rw [one_cells] at v
  rw [update_self] at w
  exact ⟨s,u,v,w⟩

#print axioms one_cells
#print axioms one_graph
#print axioms singleton
#print axioms single

end Retreat
end GNRS.Tiles
