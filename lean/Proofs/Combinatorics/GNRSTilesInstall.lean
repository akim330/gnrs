import Proofs.Combinatorics.GNRSTilesActive

/-!
# Installing a protected annulus

When a society and ring share exactly the near rim L, every edge
of the union based in the ring away from L is a ring edge. Thus
one can use the true union graph directly as the active graph.
-/

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph Disc Column Depth Depth.Surface Round Flat Steiner

universe u
variable {V : Type u} {G P E : SimpleGraph V} {L M N : List V}
  {S T Z K R C : Set V} {n d i j t : ℕ} {U : Channel P n d}

namespace Ring
variable (B : Ring P K L M)
include B

theorem ends {x y : V} (e : P.Adj x y) : x ∈ K := by
  obtain ⟨A,h⟩ := B.model
  exact A.first ((h _ _).mpr e)

theorem live (E : SimpleGraph V) (C : Set V) :
    P ≤ internal (internal E C ⊔ P) (C ∪ K) :=
  fun _ _ e => ⟨.inr e,.inr (B.ends e),.inr (B.ends e.symm)⟩

theorem installed (E : SimpleGraph V) (conn : Biconnected P K)
    (eq : C ∩ K = nodes L) (clean : Disjoint K Z) :
    Casing (internal (internal E C ⊔ P) (C ∪ K)) P Z K (nodes L) := by
  refine ⟨clean,B.inside,?_,B.circuit.connected,fun _ _ e => B.ends e,
    fun _ _ _ _ e => B.live _ _ e,?_⟩
  · intro x m
    obtain ⟨a,t⟩ := Disc.inhabited B.circuit.connected
    exact ⟨a,t,K,Set.Subset.rfl,conn.1,m,B.inside t⟩
  intro x y m off _ e
  exact e.1.resolve_left fun a => off (eq.subset ⟨a.2.1,m⟩)

/-- Joining the original active graph and the annulus preserves
the condition that every active edge is genuine and nonexceptional. -/
theorem narrow (clean : Disjoint K Z) (orig : P ≤ G)
    (ok : Narrow G E C Z) : Narrow G (internal E C ⊔ P) (C ∪ K) Z := by
  rintro x _ y _ (e|e)
  · exact ok x e.2.1 y e.2.2 e.1
  exact ⟨orig e,Set.disjoint_left.mp clean (B.ends e),
    Set.disjoint_left.mp clean (B.ends e.symm)⟩

#print axioms ends
#print axioms live
#print axioms installed
#print axioms narrow

end Ring

/-- Reopen M on the bare surface after assembling the new ring. -/
def Active.install (E : SimpleGraph V) (B : Ring P K L M) (conn : Biconnected P K)
    (w : Crossing U K (nodes L) (nodes M)) (eq : C ∩ K = nodes L) (clean : Disjoint K Z) :
    Active (internal E C ⊔ P) (C ∪ K) Z M n d :=
  ⟨P,K,L,U,B,conn,w,Set.subset_union_right,B.live E C,B.installed E conn eq clean⟩

#print axioms Active.install
end GNRS.Tiles
