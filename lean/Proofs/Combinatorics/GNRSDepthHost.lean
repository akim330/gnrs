import Proofs.Combinatorics.GNRSDepthInteriors

/-!
# The retained host and its capped graph

The auxiliary graph depends only on the ordinary base vertices
and poles. Passing to a subtype for the retained host changes the
names of the ordinary vertices twice, but every spoke keeps its
original ends. Transport the entire cellular structure by this
isomorphism, including its Euler identity.
-/

noncomputable section
open scoped Classical
namespace GNRS.Depth
open SimpleGraph Vortex

universe u
variable {V : Type u}

variable {G : SimpleGraph V} {a g p k : ℕ}


namespace Patch
variable {P : Patch G a g p k} {i j : Fin P.q} {x y : V}


namespace Trim
variable (U : Trim P)


/-- Graph after retaining the base and the trimmed parts of all cells. -/
def host := U.network.induce U.main

/-- Base edges between ordinary vertices of the retained host. -/
def ground := (Steiner.internal P.F P.Y).induce U.main

def ordinarySet : Set U.main := Subtype.val ⁻¹' P.Y

def portSet : Set U.main := Subtype.val ⁻¹' P.T

theorem inside : U.portSet ⊆ U.ordinarySet := fun _ h => P.inside h

/-- Ordinary vertices are unchanged when removing the other vertices. -/
def ord : P.Y ≃ U.ordinarySet where
  toFun x := ⟨⟨x,U.ordinary x.property⟩,x.property⟩
  invFun x := ⟨x.val,x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The same relabeling for sites. -/
def port : P.T ≃ U.portSet where
  toFun x := ⟨⟨x,U.ordinary (P.inside x.property)⟩,x.property⟩
  invFun x := ⟨x.val,x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Pole labels do not change. -/
def owner (t : U.portSet) := P.π (U.port.symm t)

/-- The canonical isomorphism of capped graphs. -/
def iso : auxiliary P.F P.Y P.T P.π ≃g auxiliary U.ground U.ordinarySet U.portSet U.owner where
  toEquiv := Equiv.sumCongr U.ord (Equiv.refl _)
  map_rel_iff' := by
    rintro (x | i) (y | j)
    · exact ⟨fun h => h.1,fun h => ⟨h,x.property,y.property⟩⟩
    all_goals rfl

def flags := relabel P.D U.iso

def mark (t : U.portSet) := P.flag (U.port.symm t)

theorem genus :
    Nat.card (U.ordinarySet ⊕ Fin P.q) + Nat.card (U.flags.faces ∅) + P.genus =
      (auxiliary U.ground U.ordinarySet U.portSet U.owner).edgeSet.ncard + 2 :=
  euler P.D U.iso P.euler

theorem pole (t : U.portSet) : U.flags.tail (U.mark t) = .inr (U.owner t) := by
  change U.iso (P.D.tail (P.flag (U.port.symm t))) = _
  rw [P.pole]
  rfl

theorem spoke (t : U.portSet) :
    U.flags.tail (U.flags.a (U.mark t)) = .inl ⟨t,U.inside t.property⟩ := by
  change U.iso (P.D.tail (P.D.a (P.flag (U.port.symm t)))) = _
  rw [P.base]
  rfl

/-- Every consecutive pair of the original order is still a
corner after restricting to the retained host. -/
theorem follows (i : Fin P.q) (j l : Fin (P.n i)) (e : j.val + 1 = l.val) :
    (U.flags.old U.mark).Adj (U.port (P.site i j)) (U.port (P.site i l)) := by
  have old := P.follow i j l e
  exact ⟨U.port.injective.ne old.1,old.2⟩

#print axioms host
#print axioms ground
#print axioms ordinarySet
#print axioms portSet
#print axioms inside
#print axioms ord
#print axioms port
#print axioms owner
#print axioms iso
#print axioms flags
#print axioms mark
#print axioms genus
#print axioms pole
#print axioms spoke
#print axioms follows

end Trim
end Patch
end GNRS.Depth
