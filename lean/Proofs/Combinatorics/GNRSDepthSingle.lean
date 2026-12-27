import Proofs.Combinatorics.GNRSDepthPlain

/-!
# A cellular witness for isolated vertices

An isolated component embeds in a single edge. Its drawing has
four flags, the two endpoint swaps, and the same involution for
side changes and corner changes. This supplies a connected witness
also for the smallest host where turning an existing vertex into
a pole would leave no spoke.
-/

noncomputable section
open scoped Classical
namespace GNRS.Depth
open SimpleGraph Vortex

universe u
variable {V : Type u}

namespace Plain
variable {G : SimpleGraph V} {r g p w m : ℕ}

namespace Single

/-- Change endpoints, keeping the side. -/
def across (i : Fin 4) : Fin 4 := if i = 0 then 2 else if i = 1 then 3 else if i = 2 then 0 else 1

/-- Change sides at the same endpoint. -/
def flip (i : Fin 4) : Fin 4 := if i = 0 then 1 else if i = 1 then 0 else if i = 2 then 3 else 2

def endpt (i : Fin 4) : Fin 2 := if i < 2 then 0 else 1

def along : Equiv.Perm (Fin 4) :=
  ⟨across,across,show ∀ i, across (across i) = i by decide,
    show ∀ i, across (across i) = i by decide⟩

def side : Equiv.Perm (Fin 4) :=
  ⟨flip,flip,show ∀ i, flip (flip i) = i by decide,
    show ∀ i, flip (flip i) = i by decide⟩

theorem link (i j : Fin 4) : endpt i = endpt j ↔
    Relation.EqvGen (fun u v => side u = v ∨ side u = v) i j := by
  constructor
  · intro h
    have all : ∀ x y, endpt x = endpt y → y = x ∨ y = flip x := by decide
    rcases all _ _ h with rfl | rfl
    · exact .refl _
    · exact .rel _ _ (.inl rfl)
  intro h
  have fixed : ∀ i, endpt i = endpt (flip i) := by decide
  induction h with
  | rel x y e =>
    rcases e with rfl | rfl <;> exact fixed x
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih jh => exact ih.trans jh

/-- The four-flag sphere map of the single edge. -/
def drawing : FlagMap (⊤ : SimpleGraph (Fin 2)) (Fin 4) where
  a := along
  b := side
  c := side
  aa := along.left_inv
  bb := side.left_inv
  cc := side.left_inv
  ab := show ∀ i, across (flip i) = flip (across i) by decide
  fa := show ∀ i, across i ≠ i by decide
  fb := show ∀ i, flip i ≠ i by decide
  fc := show ∀ i, flip i ≠ i by decide
  tail := endpt
  adj := show ∀ i, endpt i ≠ endpt (across i) by decide
  onto := show ∀ x y, x ≠ y → ∃ i, endpt i = x ∧ endpt (across i) = y by decide
  pair := show ∀ i j, endpt i = endpt j → endpt (across i) = endpt (across j) →
    j = i ∨ j = flip i by decide
  vertex := link

theorem edge_count : (⊤ : SimpleGraph (Fin 2)).edgeSet.ncard = 1 := by
  have eq : (⊤ : SimpleGraph (Fin 2)).edgeSet = {s(0,1)} := by
    ext e
    induction e using Sym2.inductionOn with
    | _ x y =>
      change x ≠ y ↔ s(x,y) = s(0,1)
      rw [Sym2.eq_iff]
      exact (show ∀ x y : Fin 2, x ≠ y ↔ x = 0 ∧ y = 1 ∨ x = 1 ∧ y = 0 by decide) x y
  rw [eq,Set.ncard_singleton]

theorem euler_eq : Nat.card (Fin 2) + Nat.card (drawing.faces ∅) + 0 =
    (⊤ : SimpleGraph (Fin 2)).edgeSet.ncard + 2 := by
  have one : Nat.card (drawing.faces ∅) = 1 :=
    drawing.single (drawing.all_faces connected_top (fun i => drawing.dual_c i))
  rw [one,edge_count,Nat.card_fin]

#print axioms across
#print axioms flip
#print axioms endpt
#print axioms along
#print axioms side
#print axioms link
#print axioms drawing
#print axioms edge_count
#print axioms euler_eq

end Single
end Plain
end GNRS.Depth
