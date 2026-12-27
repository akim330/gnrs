import Proofs.Combinatorics.GNRSGridTarget
import Mathlib.Data.Set.Finite.Lemmas

/-!
# Corners of vertex separations

For the ordered vortex construction we need separations whose
left sides increase and whose right sides decrease. Taking the
opposite corners of two separations preserves their total order.
An edge from an open side must end on the same closed side.
-/

noncomputable section
open scoped Classical
namespace GNRS.Depth
open SimpleGraph Grid

universe u
variable {V : Type u} {G : SimpleGraph V} {A B C D S T X Y : Set V}
  {n k t r : ℕ} {rim : Fin n → V}


theorem side (h : Separation G A B) (x : V) : x ∈ A ∨ x ∈ B := by
  change x ∈ A ∪ B
  rw [h.cover]
  exact Set.mem_univ _

theorem reverse (h : Separation G A B) : Separation G B A :=
  ⟨(Set.union_comm B A).trans h.cover, fun x hx y hy e => h.apart y hy x hx e.symm⟩

theorem neighbor (h : Separation G A B) {x y : V} (ha : x ∈ A) (hb : x ∉ B)
    (e : G.Adj x y) : y ∈ A := by
  by_contra na
  exact h.apart x ⟨ha,hb⟩ y ⟨(side h y).resolve_left na,na⟩ e

theorem corner (h : Separation G A B) (g : Separation G C D) :
    Separation G (A ∩ C) (B ∪ D) := by
  constructor
  · apply Set.eq_univ_of_forall
    intro x
    rcases side h x with ha | hb
    · rcases side g x with hc | hd
      · exact .inl ⟨ha,hc⟩
      · exact .inr (.inr hd)
    · exact .inr (.inl hb)
  · rintro x ⟨⟨ha,hc⟩,off⟩ y ⟨_,nh⟩ e
    exact nh ⟨neighbor h ha (fun hb => off (.inl hb)) e,
      neighbor g hc (fun hd => off (.inr hd)) e⟩

theorem opposite (h : Separation G A B) (g : Separation G C D) :
    Separation G (A ∪ C) (B ∩ D) := reverse (corner (reverse h) (reverse g))

variable [Finite V]

theorem sides (h : Separation G A B) :
    (Set.univ : Set V).ncard + (A ∩ B).ncard = A.ncard + B.ncard := by
  have eq := Set.ncard_union_add_ncard_inter A B
  rwa [h.cover] at eq

theorem balance (h : Separation G A B) (g : Separation G C D) :
    ((A ∩ C) ∩ (B ∪ D)).ncard + ((A ∪ C) ∩ (B ∩ D)).ncard =
      (A ∩ B).ncard + (C ∩ D).ncard := by
  have orig₁ := sides h
  have orig₂ := sides g
  have new₁ := sides (corner h g)
  have new₂ := sides (opposite h g)
  have left := Set.ncard_union_add_ncard_inter A C
  have right := Set.ncard_union_add_ncard_inter B D
  omega

#print axioms side
#print axioms reverse
#print axioms neighbor
#print axioms corner
#print axioms opposite
#print axioms sides
#print axioms balance

end GNRS.Depth
