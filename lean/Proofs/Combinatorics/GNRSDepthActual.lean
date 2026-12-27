import Proofs.Combinatorics.GNRSDepthSystemCentral
import Proofs.Combinatorics.GNRSLiftClique

/-!
# The actual torso after cell compression

Use only genuine edges and edges supported by a discarded connected
piece. Extra polygon sides are available for the drawing but play
no part in the graph passed to the next stage of the excluded
minor argument. Every discarded component sees at most three
retained vertices away from the apices.
-/

noncomputable section
open scoped Classical
namespace GNRS.Depth
open SimpleGraph Vortex

universe u
variable {V : Type u}

open Structure Set
variable {G H F : SimpleGraph V} {U S Z B C D T : Set V}
  {a g p k q n : ℕ} {x y : V}
namespace Surface
variable {d m : ℕ} {L : Fin q → List V} {A : Surface S (Set.range L) d}
  {cell K : Fin q → Set V} {E : Fin q → SimpleGraph V} {i j : Fin q}

/-- Complete exactly the attachments of removed components. Keep
the original ambient type, making every discarded label isolated. -/
def actual (G : SimpleGraph V) (R Z : Set V) : SimpleGraph V :=
  Steiner.internal (Disc.torso G (R ∪ Z)ᶜ) (R ∪ Z)

/-- The cell graphs on their own vertices use only genuine edges
and have no active edges at exceptional vertices. -/
def Faithful (G : SimpleGraph V) (Z : Set V)
    (cell : Fin q → Set V) (E : Fin q → SimpleGraph V) :=
  ∀ i, ∀ x ∈ cell i, ∀ y ∈ cell i, (E i).Adj x y → G.Adj x y ∧ x ∉ Z ∧ y ∉ Z

namespace System
variable (h : System G Z A cell E) (t : Trimming L cell E K)
local notation "R" => unionCells S K
local notation "H₂" => actual G R Z
include h t

theorem actual_compression [Finite V] (apex : Z.ncard ≤ a) :
    Compression G H₂ (R ∪ Z) (a+3) := by
  refine ⟨fun _ _ u v e => ⟨Disc.torso_edge _ e,u,v⟩,?_⟩
  intro C dis conn
  refine ⟨?_,((h.compression t apex).holes C dis conn).2⟩
  intro x hx y hy ne
  exact ⟨⟨ne,.inr ⟨C,fun _ m => Set.disjoint_left.mp dis m,conn,hx.2,hy.2⟩⟩,hx.1,hy.1⟩

theorem actual_system [Finite V] : System H₂ Z A K (reduced cell K E) := by
  refine ⟨fun i j ne => (h.apart i j ne).mono (t.sub i) (t.sub j),
    h.overlap t,h.orders,?_,?_⟩
  · intro x hx y hy e
    rcases e.1.2 with m|⟨C,sub,b⟩
    · exact h.live_edges t hx hy m
    have off : Disjoint C (R ∪ Z) := Set.disjoint_left.mpr (fun _ m => sub m)
    exact (h.deleted t off b.conn).1 ⟨⟨hx.1,b.left⟩,hx.2⟩ ⟨⟨hy.1,b.right⟩,hy.2⟩ e.ne
  intro C f
  have empty : Structure.rim H₂ R C \ Z = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro x ⟨⟨_,y,c,e⟩,_⟩
    exact (f.sub c).2 e.2.2
  dsimp only
  rw [empty]
  exact ⟨empty_subset _,by simp,fun _ m => m.elim⟩

theorem actual_small [Finite V] : Disc.Small G Zᶜ (R \ Z) := by
  intro C sub conn
  have off : Disjoint C (R ∪ Z) := by
    rw [Set.disjoint_left]
    rintro x m (u|v)
    · exact (sub m).2 ⟨u,(sub m).1⟩
    exact (sub m).1 v
  have contacts : Disc.ports G (R \ Z) C ⊆ Structure.rim G R C \ Z :=
    fun _ m => ⟨⟨m.1.1,m.2⟩,m.1.2⟩
  exact (Set.ncard_le_ncard contacts).trans (h.deleted t off conn).2

#print axioms actual
#print axioms Faithful
#print axioms actual_compression
#print axioms actual_system
#print axioms actual_small

end System
end Surface
end GNRS.Depth
