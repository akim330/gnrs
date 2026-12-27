import Proofs.Combinatorics.GNRSDepthSystem
import Proofs.Combinatorics.GNRSDepthSurgery

/-!
# Renumbering the cells after surgery

Replace a chosen subfamily U by n new holes. The other indices
are carried without change. The exact new number is the old
number minus the size of U plus n.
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

variable {R : Set (List V)} {g q p : ℕ} {L : Fin q → List V} {η : V → W}

open Structure
variable {G : SimpleGraph V} {a k m : ℕ} {Z C : Set V}
  {A : Surface S (Set.range L) (g+q)} {cell : Fin q → Set V}
  {vortex : Fin q → SimpleGraph V}

namespace Surface
open Function
variable {D : Surface S (Set.range L) d} {U : Set (Fin q)} {i j : Fin q}

namespace System
variable {n : ℕ} {s : Fin n} {Y : Set V} {M : Fin n → List V}
  {block : Fin n → Set V} {net : Fin n → SimpleGraph V}
  {B : Surface (S ∪ T) (Set.range M ∪ L '' Uᶜ) e}

variable {α : Type u} {f : Fin q → α} {g' : Fin n → α}

/-- Keep the complementary cells and install the new cells. -/
def index (U : Set (Fin q)) (n : ℕ) : ↥Uᶜ ⊕ Fin n ≃ Fin (q-U.ncard+n) :=
  Finite.equivFinOfCardEq (by rw [Nat.card_sum,Nat.card_coe_set_eq,Set.ncard_compl,
    Nat.card_fin,Nat.card_fin])

def revise (U : Set (Fin q)) (f : Fin q → α) (g' : Fin n → α) (t : Fin (q-U.ncard+n)) :=
  Sum.elim (fun i : ↥Uᶜ => f i) g' ((index U n).symm t)

theorem old (j : ↥Uᶜ) :
    revise U f g' (index U n (.inl j)) = f j := by simp [revise]

theorem add (j : Fin n) :
    revise U f g' (index U n (.inr j)) = g' j := by simp [revise]

theorem range_eq (U : Set (Fin q)) (f : Fin q → α) (g' : Fin n → α) :
    Set.range (revise U f g') = Set.range g' ∪ f '' Uᶜ := by
  ext a
  constructor
  · rintro ⟨t,rfl⟩
    obtain ⟨i|j,rfl⟩ := (index U n).surjective t
    · exact .inr ⟨i,i.property,(old i).symm⟩
    exact .inl ⟨j,(add j).symm⟩
  rintro (⟨j,rfl⟩|⟨i,m,rfl⟩)
  · exact ⟨_,add j⟩
  exact ⟨_,old ⟨i,m⟩⟩

/-- All vertices belonging to a selected cell, including any
shared vertices already on the surface. -/
def selected (cell : Fin q → Set V) (U : Set (Fin q)) := {x | ∃ i ∈ U, x ∈ cell i}

theorem selected_one : selected cell {i} = cell i := by ext; simp [selected]

theorem selected_two : selected cell {i,j} = cell i ∪ cell j := by
  ext
  simp [selected,or_and_right,exists_or]

theorem passive (h : Surface.System G Z D cell vortex)
    (m : T ⊆ selected cell U) (j : Fin q) (off : j ∉ U) : Disjoint T (cell j) := by
  rw [Set.disjoint_left]
  intro x hx h₁
  obtain ⟨i,hi,h₂⟩ := m hx
  exact Set.disjoint_left.mp (h.apart i j (fun e => off (e ▸ hi))) h₂ h₁

theorem away (h : Surface.System G Z D cell vortex)
    (m : T ⊆ selected cell U) : ∀ x y, Rim (L '' Uᶜ) x y → x ∉ T := by
  rintro x y ⟨_,⟨j,off,rfl⟩,e⟩ hx
  exact Set.disjoint_left.mp (h.passive m j off) hx (h.inside j e.left)

theorem meet_active (h : Surface.System G Z D cell vortex) (m : T ⊆ cell i) :
    S ∩ T = nodes (L i) ∩ T := by
  rw [← h.meet i,Set.inter_assoc,Set.inter_eq_self_of_subset_right m]

#print axioms index
#print axioms revise
#print axioms old
#print axioms add
#print axioms range_eq
#print axioms selected
#print axioms selected_one
#print axioms selected_two
#print axioms passive
#print axioms away
#print axioms meet_active

end System
end Surface
end GNRS.Depth
