import Proofs.Combinatorics.GNRSDepthFaithful

/-!
# Preserving one excluded biclique order at every stage

When every target vertex has a neighbor, no branch of a minor
model can use a discarded isolated label. Pull the model into
the torso induced on the retained nonexceptional vertices, then
use the lifting theorem for attachments of size at most three.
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

open Problem

/-- The graph with exceptional vertices removed excludes a balanced
biclique of the indicated order on each bank. -/
def NoBiclique (G : SimpleGraph V) (Z : Set V) (r : ℕ) :=
  ¬ Minor (completeBipartiteGraph (Fin r) (Fin r)) (G.induce Zᶜ)

theorem NoBiclique.of_clique (h : ¬ Minor (⊤ : SimpleGraph (Fin n)) G) (Z : Set V) :
    NoBiclique G Z n := by
  intro m
  exact h (((Lift.pairs (Fin n)).trans m).injective_map Subtype.val Subtype.val_injective
    (fun _ _ e => e))

theorem NoBiclique.enlarge (h : NoBiclique G Z n) (sub : Z ⊆ T) :
    NoBiclique G T n := by
  intro m
  let f (v : ↥Tᶜ) : ↥Zᶜ := ⟨v,fun z => v.property (sub z)⟩
  exact h (m.injective_map f (fun _ _ e => Subtype.ext (congrArg (fun t : ↥Zᶜ => t.val) e))
    (fun _ _ e => e))

theorem NoBiclique.clique (h : NoBiclique G Z n) :
    ¬ Minor (⊤ : SimpleGraph (Fin (n+n))) (G.induce Zᶜ) :=
  fun m => h ((Lift.banks n).trans m)

/-- Discarded labels are isolated. Every branch set has at least
one incident edge, and connectivity supplies the other vertices. -/
theorem actual_minor {I : Type*} {J : SimpleGraph I}
    (live : ∀ i, ∃ j, J.Adj i j)
    (minor : Minor J ((actual G U Z).induce Zᶜ)) :
    Minor J ((Disc.torso G (Zᶜ \ (U \ Z))).induce (U \ Z)) := by
  have eq : Zᶜ \ (U \ Z) = (U ∪ Z)ᶜ := by
    ext
    simp only [Set.mem_sdiff,Set.mem_compl_iff,Set.mem_union]
    tauto
  rw [eq]
  obtain ⟨B,m⟩ := Lift.model_of_induced minor
  have inside (i : I) : B i ⊆ U \ Z := by
    intro v hv
    obtain ⟨j,h⟩ := live i
    obtain ⟨x,hx,y,_,e⟩ := m.edge i j h
    have c : v ∈ U ∪ Z :=
      Disc.propagate (m.conn i) hx e.2.1 (fun _ _ _ _ a _ => a.2.2) hv
    exact ⟨c.resolve_right (m.inside i hv),m.inside i hv⟩
  apply Lift.Model.induced (B := B)
  refine ⟨inside,?_,m.apart,?_⟩
  · intro i
    apply (m.conn i).mono
    intro x y e
    exact e.1
  intro i j adj
  obtain ⟨x,u,y,v,e⟩ := m.edge i j adj
  exact ⟨x,u,y,v,e.1⟩

namespace System
variable (h : System G Z A cell E) (t : Trimming L cell E K)
local notation "R" => unionCells S K
include h t

theorem actual_excludes [Finite V] (no : NoBiclique G Z n) :
    NoBiclique (actual G R Z) Z n := by
  intro minor
  apply no
  apply Lift.lift_biclique (h.actual_small t) (fun _ m => m.2)
  refine actual_minor ?_ minor
  rintro (i|i)
  · exact ⟨.inr i,by simp [completeBipartiteGraph]⟩
  exact ⟨.inl i,by simp [completeBipartiteGraph]⟩

/-- Compress every selected cell in one step. The graph for the
next stage has exactly the same excluded biclique parameter. -/
theorem actual_all [Finite V] (apex : Z.ncard ≤ a) (ok : Faithful G Z cell E)
    (no : NoBiclique G Z n) :
    Compression G (actual G R Z) (R ∪ Z) (a+3) ∧
    System (actual G R Z) Z A K (reduced cell K E) ∧
    Faithful (actual G R Z) Z K (reduced cell K E) ∧
    NoBiclique (actual G R Z) Z n :=
  ⟨h.actual_compression t apex,h.actual_system t,h.actual_faithful t ok,h.actual_excludes t no⟩

#print axioms NoBiclique
#print axioms NoBiclique.of_clique
#print axioms NoBiclique.enlarge
#print axioms NoBiclique.clique
#print axioms actual_minor
#print axioms actual_excludes
#print axioms actual_all

end System
end Surface
end GNRS.Depth
