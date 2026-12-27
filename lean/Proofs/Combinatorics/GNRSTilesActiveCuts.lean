import Proofs.Combinatorics.GNRSTilesInstall

/-!
# Interior cuts in the actual cell graph

Restricting to the internal cell graph keeps the residual graph
inside the active society even when the old rim has incident edges
of the bare surface. Every excluded biclique bound passes unchanged
to this graph, so all halo and channel obstructions remain available.
-/

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph Disc Column Depth Depth.Surface Round Flat Steiner

universe u
variable {V : Type u} {G P E : SimpleGraph V} {L M N : List V}
  {S T Z K R C : Set V} {n d i j t : ℕ} {U : Channel P n d}

theorem internal_no (ok : Narrow G E T Z) (no : NoBiclique G Z t) :
    NoBiclique (internal E T) Z t := by
  have h : Narrow G (internal E T) Zᶜ Z :=
    fun x _ y _ e => ok x e.2.1 y e.2.2 e.1
  exact h.excludes no

variable [Fintype V]
namespace Active
variable (a : Active E T Z M n d)

/-- All cuts use the same rotation. In particular the nesting
inequalities apply to the core of every selected row. -/
structure Cuts (a : Active E T Z M n d) (D : Rotation a.P) : Prop where
  nest : Nest (internal E T) Z a.K (nodes a.L) D a.U
  layer : ∀ i, 0 < i → i < d →
    ∀ h : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel i).rim,
      Ring (h.sheet a.robust).graph h.core (a.U.wheel i).rim M ∧
      Biconnected (h.sheet a.robust).graph h.core

theorem cuts : ∃ D, a.Cuts D := by
  obtain ⟨D,u,f⟩ := a.crossing.cuts a.ring a.robust a.casing
  exact ⟨D,u,fun i hi id h => ⟨(f i hi id h).1,(f i hi id h).2.1⟩⟩

variable {a} {D : Rotation a.P}
  (h : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel i).rim)

/-- The whole global residual graph is already restricted to
the new society. -/
theorem rest_le : h.rest ≤ internal E (T ∩ h.society) :=
  fun _ _ e => ⟨e.1.1.1,⟨e.1.1.2.1,h.before e⟩,e.1.1.2.2,h.before e.symm⟩

theorem excludes (ok : Narrow G E T Z) (no : NoBiclique G Z t) :
    ¬ Problem.Minor (⊤ : SimpleGraph (Fin (t+t))) h.rest :=
  h.excludes (internal_no ok no)

theorem available (u : a.Cuts D) (hi : 0 < i) (id : i < d) :
    nodes (a.U.wheel i).rim ⊆ T ∩ h.society :=
  fun _ m => ⟨a.sub (u.nest.near i hi id.le m).1,h.in_society m⟩

theorem collar (u : a.Cuts D) (hi : 0 < i) (id : i < d) (ok : Narrow G E T Z) :
    Collar E T M (h.sheet a.robust).graph h.core (a.U.wheel i).rim h.rest (T ∩ h.society) :=
  h.collar a.robust (u.layer i hi id h).1 a.sub
    (fun x hx y hy e => ⟨⟨e,hx,hy⟩,(ok x hx y hy e).2⟩)

#print axioms Cuts
#print axioms cuts
#print axioms rest_le
#print axioms excludes
#print axioms available
#print axioms collar

end Active
#print axioms internal_no
end GNRS.Tiles
