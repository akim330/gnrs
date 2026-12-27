import Proofs.Combinatorics.GNRSVortexCore

/-!
# Relabeling a capped flag map

Restricting a host to its retained torso changes the subtype
used for ordinary vertices. A graph isomorphism transports the
tails of the flags. The three flag involutions, the facial
equivalence relation and the corner relation stay unchanged.
-/

noncomputable section
open scoped Classical
namespace GNRS.Depth
open SimpleGraph Vortex

universe u
variable {V : Type u}

variable {W I : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
  (D : FlagMap G I) (e : G ≃g H)

/-- The same incidence structure, with vertex labels carried by
the graph isomorphism. -/
def relabel : FlagMap H I where
  a := D.a
  b := D.b
  c := D.c
  aa := D.aa
  bb := D.bb
  cc := D.cc
  ab := D.ab
  fa := D.fa
  fb := D.fb
  fc := D.fc
  tail i := e (D.tail i)
  adj i := e.map_rel_iff.mpr (D.adj i)
  onto := by
    intro x y adj
    obtain ⟨u,rfl⟩ := e.surjective x
    obtain ⟨v,rfl⟩ := e.surjective y
    obtain ⟨i,left,right⟩ := D.onto u v (e.map_rel_iff.mp adj)
    exact ⟨i,congrArg e left,congrArg e right⟩
  pair i j h g := D.pair i j (e.injective h) (e.injective g)
  vertex i j := e.injective.eq_iff.trans (D.vertex i j)

theorem faces : (relabel D e).faces ∅ = D.faces ∅ := by
  have eq : (relabel D e).Step ∅ = D.Step ∅ := by
    funext i j
    simp only [FlagMap.Step,Set.notMem_empty,and_false,or_false]
    rfl
  rw [FlagMap.faces,FlagMap.faces,eq]

theorem euler {g : ℕ} (h : Nat.card V + Nat.card (D.faces ∅) + g = G.edgeSet.ncard + 2) :
    Nat.card W + Nat.card ((relabel D e).faces ∅) + g = H.edgeSet.ncard + 2 := by
  rw [faces,← Nat.card_congr e.toEquiv,h,← Nat.card_coe_set_eq,← Nat.card_coe_set_eq,
    Nat.card_congr e.mapEdgeSet]

#print axioms relabel
#print axioms faces
#print axioms euler

end GNRS.Depth
