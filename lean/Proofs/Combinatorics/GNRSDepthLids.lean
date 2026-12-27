import Proofs.Combinatorics.GNRSDepthPlug

/-!
# Several holes with vertex-disjoint cyclic orders

The intermediate mesh records the exact edge set and remaining
boundary, plus the necessary angles at poles already attached.
The order of closing the holes will not matter.
-/

noncomputable section
open scoped Classical
namespace GNRS.Depth
open SimpleGraph Vortex

universe u
variable {V : Type u}

open Relation Disc
variable {J K W : Type u} {P : J → V → V → Prop} {Q : K → V → V → Prop}
  {S T : Set V} {d e n : ℕ} {x y z t u v : V} {i j k : J}

variable {g q : ℕ} {L : Fin q → List V} {b : Fin q → V}
  {A : Set (Fin q)} {r s : Fin q}

/-- Every hole is a simple cycle and a vertex has at most one
perimeter index. -/
structure Perimeters (L : Fin q → List V) : Prop where
  nd : ∀ i, (L i).Nodup
  long : ∀ i, 3 ≤ (L i).length
  unique : ∀ ⦃i j x⦄, x ∈ L i → x ∈ L j → i = j

/-- A fan spoke in either direction. -/
def Spoke (z : V) (L : List V) (x y : V) := x = z ∧ y ∈ L ∨ x ∈ L ∧ y = z

/-- Starting with S and polygon boundaries P, attach the poles
indexed by A and keep the other openings available. -/
structure Lids (S : Set V) (P : J → V → V → Prop) (g : ℕ)
    (L : Fin q → List V) (b : Fin q → V) (A : Set (Fin q)) (Q : K → V → V → Prop) : Prop where
  mesh : Mesh (S ∪ b '' A) Q (g + q - A.ncard)
  border : ∀ x y, Exposed Q x y ↔ ∃ i ∉ A, Border (L i) x y
  sides : ∀ x y, Side Q x y ↔ Side P x y ∨ ∃ i ∈ A, Spoke (b i) (L i) x y
  angle : ∀ i ∈ A, ∀ x y, Next (L i) x y → Angle Q (b i) x y

namespace Lids
variable (H : Lids S P g L b A Q)

theorem start (M : Mesh S P (g+q)) (rim : ∀ x y, Exposed P x y ↔ ∃ i, Border (L i) x y) :
    Lids S P g L b ∅ P := by
  refine ⟨?_,?_,?_,?_⟩
  · simpa using M
  · simpa using rim
  · simp
  simp

include H

theorem open_cycle (free : r ∉ A) : ∀ ⦃x y⦄, Border (L r) x y → Exposed Q x y :=
  fun _ _ h => (H.border _ _).mpr ⟨r,free,h⟩

omit H in
theorem new_pole (inj : Function.Injective b) (off : ∀ i, b i ∉ S) (free : r ∉ A) :
    b r ∉ S ∪ b '' A := by
  rintro (h|⟨s,h,e⟩)
  · exact off _ h
  exact free (inj e ▸ h)

theorem new_sides (legs : Perimeters L) (free : r ∉ A) :
    Side (glue Q (polygons (fan (b r) (L r)))) x y ↔
      Side P x y ∨ ∃ i ∈ insert r A, Spoke (b i) (L i) x y := by
  rw [Mesh.fan_sides (legs.long r) (H.open_cycle free),H.sides]
  change (_ ∨ _) ∨ Spoke _ _ _ _ ↔ _
  simp only [Set.mem_insert_iff,or_and_right,exists_or,exists_eq_left]
  rw [or_assoc]
  exact or_congr Iff.rfl or_comm

theorem new_border (legs : Perimeters L) :
    Exposed Q x y ∧ ¬Border (L r) x y ↔ ∃ i ∉ insert r A, Border (L i) x y := by
  rw [H.border]
  constructor
  · rintro ⟨⟨i,hi,m⟩,h⟩
    exact ⟨i,fun e => h ((e.resolve_right hi) ▸ m),m⟩
  rintro ⟨i,hi,e⟩
  exact ⟨⟨i,fun a => hi (.inr a),e⟩,fun k => hi (.inl (legs.unique e.left k.left))⟩

theorem add [Finite V] (legs : Perimeters L)
    (inj : Function.Injective b) (off : ∀ i, b i ∉ S) (free : r ∉ A) :
    Lids S P g L b (insert r A) (glue Q (polygons (fan (b r) (L r)))) := by
  have fresh := new_pole inj off free
  have ready := H.open_cycle free
  refine ⟨?_,?_,fun _ _ => H.new_sides legs free,?_⟩
  · rw [Set.image_insert_eq,Set.union_insert]
    apply H.mesh.plug (legs.nd r) (legs.long r) fresh ready
    have bound := Set.ncard_le_ncard (Set.subset_univ (insert r A))
    rw [Set.ncard_insert_of_notMem free,Set.ncard_univ,Nat.card_fin] at bound
    rw [Set.ncard_insert_of_notMem free]
    omega
  · intro x y
    rw [H.mesh.fan_border (legs.nd r) (legs.long r) fresh ready,H.new_border legs]
  rintro i (rfl|hi) x y e
  · obtain ⟨k,u,v⟩ := Fan.angle (p := b i) e
    exact ⟨.inr k,u,v⟩
  obtain ⟨k,u,v⟩ := H.angle i hi x y e
  exact ⟨.inl k,u,v⟩

#print axioms Perimeters
#print axioms Spoke
#print axioms Lids
#print axioms start
#print axioms open_cycle
#print axioms new_pole
#print axioms new_sides
#print axioms new_border
#print axioms add

end Lids
end GNRS.Depth
