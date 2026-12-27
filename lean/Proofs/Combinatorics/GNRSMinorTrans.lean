import Proofs.Combinatorics.GNRSProblem
import Proofs.Combinatorics.GNRSDiscPath

/-!
# Transporting branch-set minors

Use the exact GNRS minor predicate, with no requirement that a
branch have edges or that its host be finite. In particular a model
of a matching on an augmented grid can be composed with a clique
model in that augmented grid.
-/

namespace GNRS.Problem
open SimpleGraph Disc

variable {I J V : Type*} {F : SimpleGraph I} {H : SimpleGraph J} {G : SimpleGraph V}

/-- Collect all host vertices representing a specified set of indices. -/
def branchUnion (B : J → Set V) (A : Set J) : Set V :=
  {x | ∃ j ∈ A, x ∈ B j}

/-- A connected set of indices gives a connected set in the host.
Propagate reachability from one vertex through adjacent branches. -/
theorem branchUnion_connected {B : J → Set V} {A : Set J}
    (c : ∀ j, (G.induce (B j)).Connected)
    (e : ∀ j k, H.Adj j k → ∃ x ∈ B j, ∃ y ∈ B k, G.Adj x y)
    (h : (H.induce A).Connected) : (G.induce (branchUnion B A)).Connected := by
  obtain ⟨j,hj⟩ := inhabited h
  obtain ⟨x,hx⟩ := inhabited (c j)
  have sub (k) (hk : k ∈ A) : B k ⊆ branchUnion B A := fun _ p => ⟨k,hk,p⟩
  apply Via.gather (sub j hj hx)
  rintro y ⟨k,hk,hy⟩
  let P (u : J) := ∀ z ∈ B u, Via G (branchUnion B A) x z
  have start : P j := fun _ hz => Via.along (c j) (sub j hj) hx hz
  have step (a) (_ : a ∈ A) (b) (hb : b ∈ A) (ab : H.Adj a b) (p : P a) : P b := by
    obtain ⟨u,hu,v,hv,adj⟩ := e a b ab
    exact fun z hz => ((p u hu).step (sub b hb hv) adj).trans (Via.along (c b) (sub b hb) hv hz)
  exact propagate (P := P) h hj start step hk y hy

/-- Compose the two models before discarding any of their vertices. -/
theorem Minor.trans (a : Minor F H) (b : Minor H G) : Minor F G := by
  obtain ⟨A,c,d,e⟩ := a
  obtain ⟨B,c',d',e'⟩ := b
  refine ⟨fun i => branchUnion B (A i),fun i => branchUnion_connected c' e' (c i),?_,?_⟩
  · intro i j ne
    apply Set.disjoint_left.mpr
    rintro _ ⟨u,ui,xu⟩ ⟨v,vj,xv⟩
    have uv : u ≠ v := fun h => Set.disjoint_left.mp (d i j ne) (h ▸ ui) vj
    exact Set.disjoint_left.mp (d' u v uv) xu xv
  intro i j ij
  obtain ⟨u,ui,v,vj,uv⟩ := e i j ij
  obtain ⟨x,hx,y,hy,xy⟩ := e' u v uv
  exact ⟨x,⟨u,ui,hx⟩,y,⟨v,vj,hy⟩,xy⟩

#print axioms branchUnion
#print axioms branchUnion_connected
#print axioms Minor.trans

end GNRS.Problem
