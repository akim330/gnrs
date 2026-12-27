import Proofs.Combinatorics.GNRSDepthCrowned

/-!
# A capped cellular embedding with all the requested orders

After all holes have been filled there is a flag map of the
auxiliary graph. The old order at each pole includes the required
linear order, measured on the original positions of its hole.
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

namespace Surface
variable (A : Surface S (Set.range L) (g+q)) (H : Perimeters L)

/-- The closed mesh and the common face on every successive
pair of spokes. The ordinary vertex labels remain untouched. -/
structure Capping (A : Surface S (Set.range L) (g+q)) where
  J : Type u
  P : J → A.W ⊕ Fin q → A.W ⊕ Fin q → Prop
  whole : Whole A.crown A.mark P g
  angle : ∀ i x y, Next (L i) x y →
    Angle P (.inr i) (.inl (A.label x)) (.inl (A.label y))

include H in
theorem capping : Nonempty (Capping A) := by
  let _ := A.finite
  have old : Function.Injective (Sum.inl : A.W → A.W ⊕ Fin q) := Sum.inl_injective
  have pole : Function.Injective (Sum.inr : Fin q → A.W ⊕ Fin q) := Sum.inr_injective
  obtain ⟨J,P,M,closed,sides,angle⟩ := (Promote.mesh old A.mesh).close_all A.promoted
    ((H.map A.injective).map old) pole (by rintro i ⟨x,_,e⟩; cases e)
  rw [← A.mark_range] at M
  exact ⟨⟨J,P,⟨M,A.mark_inj,closed,fun x y => (sides _ _).trans (A.crown_edges H x y)⟩,
    fun i x y e => angle i _ _ ((e.map A.label).map _)⟩⟩

namespace Capping
variable {A : Surface S (Set.range L) (g+q)} (D : Capping A)

def rings (h : Perimeters L) : Rings A.W where
  F := A.graph
  Y := A.base
  T := Perimeters.ports A.label L
  inside := A.ports h
  q := q
  π := Perimeters.owner
  n i := (L i).length
  positive i := (by have := h.long i; omega)
  site := Perimeters.site A.label L
  owner := h.named A.injective
  exactSite := h.exact A.injective
  connected := D.whole.connected

theorem aligned (h : Perimeters L) : (D.rings h).Aligned D.whole.tiles := by
  intro i b c s
  exact D.angle i _ _ (Next.get (L i) b c s)

/-- The host may have subdivision vertices, yet every exposed
perimeter uses precisely the original positions at the old labels. -/
def cap (h : Perimeters L) {m : ℕ} (poles : q ≤ max 1 p) (genus : g ≤ m) :
    Cap A.W m p := by
  let _ := A.finite
  let _ := D.whole.mesh.finite
  exact (D.rings h).cap D.whole.tiles (D.aligned h) poles genus D.whole.euler

#print axioms Capping
#print axioms capping
#print axioms rings
#print axioms aligned
#print axioms cap

end Capping
end Surface
end GNRS.Depth
