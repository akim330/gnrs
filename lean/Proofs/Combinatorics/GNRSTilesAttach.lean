import Proofs.Combinatorics.GNRSTilesRetreatOne

/-!
# Simultaneous attachment of disjoint annuli

Use the order function that changes exactly the selected indices.
At the next index its old rim still belongs to the bare surface
and meets no annulus inserted previously. Partial attachments can
be taken in any order, with the same ordinary edges.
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
variable {g : Fin q → List V} {B : Surface T (Set.range g) m}
  {I : Set (Fin q)} {Y : Fin q → Set V} {H : Fin q → SimpleGraph V}

namespace Retreat
variable {J : Set (Fin q)}

/-- The names of the holes after attaching the annuli indexed by J. -/
def rimsAt (f g : Fin q → List V) (J : Set (Fin q)) (k : Fin q) :=
  if k ∈ J then g k else f k

def baseAt (S : Set V) (Y : Fin q → Set V) (J : Set (Fin q)) := S ∪ ⋃ k ∈ J, Y k

theorem rims_insert :
    rimsAt f g (insert k J) = update (rimsAt f g J) k (g k) := by
  funext j
  by_cases eq : j = k
  · subst j
    simp [rimsAt]
  simp [rimsAt,eq]

theorem base_insert : baseAt S Y (insert k J) = baseAt S Y J ∪ Y k := by
  simp [baseAt,Set.union_comm,Set.union_left_comm]

variable (A : Surface S (Set.range f) m) (orders : Perimeters f)
  (meet : ∀ k ∈ I, S ∩ Y k = nodes (f k))
  (apart : ∀ k ∈ I, ∀ l ∈ I, k ≠ l → Disjoint (Y k) (Y l))
  (ring : ∀ k ∈ I, Ring (H k) (Y k) (g k) (f k))
  (live : k ∈ I) (sub : J ⊆ I)

include meet apart live sub

theorem partial_meet (free : k ∉ J) :
    baseAt S Y J ∩ Y k = nodes (rimsAt f g J k) := by
  rw [rimsAt,ite_eq_right free,← meet k live]
  refine Set.Subset.antisymm ?_ (Set.inter_subset_inter Set.subset_union_left Set.Subset.rfl)
  rintro x ⟨a,b⟩
  refine ⟨a.resolve_right ?_,b⟩
  intro h
  obtain ⟨j,p⟩ := Set.mem_iUnion.mp h
  obtain ⟨m,t⟩ := Set.mem_iUnion.mp p
  exact Set.disjoint_left.mp (apart k live j (sub m) (fun e => free (e.symm ▸ m))) b t

include A orders ring

theorem partial_clear : ∀ x y, Rim (others (rimsAt f g J) k) x y → x ∉ Y k := by
  rintro x y ⟨_,⟨l,ne,rfl⟩,edge⟩ m
  have a := edge.left
  by_cases h : l ∈ J
  · rw [rimsAt,ite_eq_left h] at a
    exact Set.disjoint_left.mp (apart l (sub h) k live ne) ((ring l (sub h)).inside a) m
  rw [rimsAt,ite_eq_right h] at a
  have xS := Depth.Strip.listed A (Set.mem_range_self l)
    ((by decide : 2 ≤ 3).trans (orders.long l)) a
  exact ne (orders.unique a ((meet k live).subset ⟨xS,m⟩))

theorem step (free : k ∉ J)
    (D : Surface (baseAt S Y J) (Set.range (rimsAt f g J)) m) :
    ∃ B : Surface (baseAt S Y (insert k J)) (Set.range (rimsAt f g (insert k J))) m,
      ∀ x y, B.Edge x y ↔ D.Edge x y ∨ (H k).Adj x y := by
  have r : Ring (H k) (Y k) (g k) (rimsAt f g J k) := by
    rw [rimsAt,ite_eq_right free]
    exact ring k live
  obtain ⟨U,h⟩ := (D.focus k).slide r.swap (partial_meet meet apart live sub free)
    (partial_clear (A := A) orders meet apart ring live sub)
  rw [base_insert,rims_insert]
  exact ⟨U.reindex (replace_eq _ _ _),h⟩

#print axioms rimsAt
#print axioms baseAt
#print axioms rims_insert
#print axioms base_insert
#print axioms partial_meet
#print axioms partial_clear
#print axioms step

end Retreat
end GNRS.Tiles
