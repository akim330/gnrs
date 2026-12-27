import Proofs.Combinatorics.GNRSDepthInstall
import Proofs.Combinatorics.GNRSDepthBiclique

/-!
# No additional graph edges from strip surgery

The graph behind a strip uses only genuine surviving edges.
This controls both repeated surgeries on the same society and
the excluded minor passed to a later local search.
-/

noncomputable section
open scoped Classical
namespace GNRS.Depth
open SimpleGraph Vortex

universe u
variable {V : Type u}

open Disc
variable {S T S' K C E Y Z : Set V}
  {R R' R'' H : Set (List V)} {D : Set (List V)}
  {G F P : SimpleGraph V} {d e g n k : ℕ} {L M : List V} {x y : V}
namespace Surface

/-- On active vertices, every edge comes from the old graph and
avoids each paid vertex. -/
def Narrow (G F : SimpleGraph V) (C Y : Set V) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, F.Adj x y → G.Adj x y ∧ x ∉ Y ∧ y ∉ Y

theorem narrow_residual :
    Narrow G (residual G K T Y R) (survivors K T R) Y :=
  fun _ _ _ _ h => ⟨h.1,h.2.1.2,h.2.2.2⟩

theorem Narrow.trans (h : Narrow G F C Y) (u : Narrow F P E Z) (sub : E ⊆ C) :
    Narrow G P E (Y ∪ Z) := by
  intro x hx y hy adj
  obtain ⟨m,a,b⟩ := u x hx y hy adj
  obtain ⟨e,j,l⟩ := h x (sub hx) y (sub hy) m
  exact ⟨e,not_or.mpr ⟨j,a⟩,not_or.mpr ⟨l,b⟩⟩

theorem Narrow.restrict (h : Narrow G F C Y) (sub : E ⊆ C) :
    Narrow G F E Y :=
  fun _ m _ n e => h _ (sub m) _ (sub n) e

open Problem

/-- All branch vertices of a model of a target without isolated
vertices lie off the exceptional set. -/
theorem Narrow.minor (h : Narrow G F C Y) {I : Type*} {J : SimpleGraph I}
    (live : ∀ i, ∃ j, J.Adj i j) (m : Minor J (F.induce C)) :
    Minor J (G.induce Yᶜ) := by
  obtain ⟨B,w⟩ := Lift.model_of_induced m
  apply Lift.Model.induced (B := B)
  refine ⟨?_,?_,w.apart,?_⟩
  · intro i x hx
    obtain ⟨j,k⟩ := live i
    obtain ⟨u,a,v,b,e⟩ := w.edge i j k
    have start := (h _ (w.inside i a) _ (w.inside j b) e).2.1
    exact Disc.propagate (w.conn i) a start
      (fun _ p _ q f _ => (h _ (w.inside i p) _ (w.inside i q) f).2.2) hx
  · intro i
    apply (w.conn i).mono
    intro x y e
    exact (h _ (w.inside i x.property) _ (w.inside i y.property) e).1
  intro i j g
  obtain ⟨u,a,v,b,e⟩ := w.edge i j g
  exact ⟨u,a,v,b,(h _ (w.inside i a) _ (w.inside j b) e).1⟩

theorem Narrow.excludes (h : Narrow G F C Y) (no : NoBiclique G Y n) :
    ¬ Minor (completeBipartiteGraph (Fin n) (Fin n)) (F.induce C) := by
  intro model
  apply no
  refine h.minor ?_ model
  rintro (i|i)
  · exact ⟨.inr i,by simp [completeBipartiteGraph]⟩
  exact ⟨.inl i,by simp [completeBipartiteGraph]⟩

theorem Faithful.narrow {q : ℕ} {cell : Fin q → Set V} {vortex : Fin q → SimpleGraph V}
    (h : Faithful G Z cell vortex) (i : Fin q) : Narrow G (vortex i) (cell i) Z :=
  h i

theorem Faithful.excludes {q : ℕ} {cell : Fin q → Set V} {vortex : Fin q → SimpleGraph V}
    (h : Faithful G Z cell vortex) (no : NoBiclique G Z n) (i : Fin q) :
    ¬ Minor (⊤ : SimpleGraph (Fin (n+n))) ((vortex i).induce (cell i)) :=
  fun m => (h.narrow i).excludes no ((Lift.banks n).trans m)

#print axioms Narrow
#print axioms narrow_residual
#print axioms Narrow.trans
#print axioms Narrow.restrict
#print axioms Narrow.minor
#print axioms Narrow.excludes
#print axioms Faithful.narrow
#print axioms Faithful.excludes

end Surface
end GNRS.Depth
