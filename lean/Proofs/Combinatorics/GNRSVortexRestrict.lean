import Proofs.Combinatorics.GNRSVortexOrder
import Proofs.Combinatorics.GNRSMinorComponent

/-!
# Restricting an ordered vortex

Keep the entire list of positions when restricting to a component.
Some bags become empty. All remaining vertices have exactly their
old occurrence sets, and the order obstruction is inherited by
lifting disjoint connected sets back to the original graph. This
lets us handle disconnected hosts without any completion of a vortex.
-/

noncomputable section
namespace GNRS.Vortex
open SimpleGraph Problem

variable {V : Type*} {G F : SimpleGraph V} {Z : Set V} {n w : ℕ}

/-- A connection in the induced graph gives a connection between
the very same positions before restriction. -/
lemma Clean.induce {pos : V → Fin (n+1)} (h : Clean F Z pos) (S : Set V) :
    Clean (F.induce S) {x | x.val ∈ Z} (fun x => pos x.val) := by
  intro a ha b hb c hc d hd ab bc cd A C ca cc dis aA cA bC dC
  let f (B : Set S) (x : B) : V := x.val.val
  have lift (B : Set S) (conn : ((F.induce S).induce B).Connected) :
      (F.induce (Set.range (f B))).Connected :=
    connected_range conn (f B) (fun _ _ e _ => e)
  refine h a ha b hb c hc d hd ab bc cd _ _ (lift A ca) (lift C cc) ?_
    ⟨⟨a,aA⟩,rfl⟩ ⟨⟨c,cA⟩,rfl⟩ ⟨⟨b,bC⟩,rfl⟩ ⟨⟨d,dC⟩,rfl⟩
  apply Set.disjoint_left.mpr
  rintro _ ⟨x,rfl⟩ ⟨y,eq⟩
  have he : y.val = x.val := Subtype.ext eq
  exact Set.disjoint_left.mp dis x.property (he ▸ y.property)

namespace Ordered
variable [Finite V] (D : Ordered G Z F w n)

/-- The original order works even for a component with no surviving
perimeter points at all. The extra edges remain covered locally. -/
def induce (S : Set V) :
    Ordered (G.induce S) {x | x.val ∈ Z} (F.induce S) w n where
  sub := fun _ _ e => D.sub e
  cover := fun _ _ e => D.cover _ _ e
  bag := fun i => {x | x.val ∈ D.bag i}
  small := by
    intro i
    refine le_trans ?_ (D.small i)
    exact Set.ncard_le_ncard_of_injOn Subtype.val (fun _ h => h)
      Subtype.val_injective.injOn (Set.toFinite _)
  occurs := fun x hx => D.occurs x hx
  extra := fun x y e ne => D.extra x y e ne
  pos := fun x => D.pos x
  site := fun x hx y e => D.site x hx y e
  clean := D.clean.induce S

include D in
/-- Uniform clique exclusion for the original ordered object with
no connectedness requirement. -/
theorem excludes_all {r : ℕ} (base : ¬ Minor (⊤ : SimpleGraph (Fin r)) F) :
    ¬ Minor (⊤ : SimpleGraph (Fin (r + (3*w+1)))) G := by
  apply Minor.exclude_components (by omega)
  intro C
  apply (D.induce C.supp).excludes C.connected_toSimpleGraph
  exact fun hm => base (hm.injective_map Subtype.val Subtype.val_injective (fun _ _ e => e))

end Ordered

#print axioms Clean.induce
#print axioms Ordered.induce
#print axioms Ordered.excludes_all

end GNRS.Vortex
