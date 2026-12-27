import Proofs.Combinatorics.GNRSRouteMarks

/-!
# Initial hooks avoid each other

Hooks from distinct chords stay in disjoint reserves. The hooks
of a single chord might at first seem to require a special choice.
In fact any contact would furnish a connection between the ports
in the outer part, which the barrier argument already ruled out.
-/

noncomputable section
open scoped Classical
namespace GNRS.Route
open SimpleGraph Disc Bend Set Mark

variable {V : Type*} {n : ℕ} {G H : SimpleGraph V} {f : Fin n → V}
  {M : Family n} {p : Chord n} {U : Boxes V n} {I Y C : Set V}
  {a b : Fin n} {x y : V}

lemma Arm.outer (s : Band G H I f) (A : Arm H (Set.range f) Y x) :
    Disjoint (nodes A.path) I := by
  obtain ⟨i,e⟩ := A.source
  exact s.off A.line.conn (e.symm ▸ A.line.finish : f i ∈ A.path)

/-- Inside a reserve the whole arm avoids the inner region. -/
lemma Arm.via (s : Band G H I f) (A : Arm H (Set.range f) Y x) (e : A.tip = f a)
    (sub : nodes A.path ⊆ C) (u : y ∈ nodes A.path) : Via G (C \ I) (f a) y := by
  rw [← e]
  exact via_sub s.sub (Via.along A.line.conn
    (fun _ h => ⟨sub h,Set.disjoint_left.mp (A.outer s) h⟩) A.line.finish u)

/-- Label the hooks by the original marked ports. Their first
points will not change throughout the rerouting process. -/
structure Initial (H : SimpleGraph V) (f : Fin n → V) (M : Family n)
    (U : Boxes V n) (r : Mark M → V) where
  paths : Rack H (Set.range f) (targets M U) r
  place : ∀ i, r i ∈ (U (owner i)).core
  port : ∀ i, (paths.arm i).tip = f i
  sub : ∀ i, nodes (paths.arm i).path ⊆ (U (owner i)).body

lemma Packing.initialize (w : Packing G H f M U) (m : Crooked M) (s : Band G H I f) :
    ∃ r, Nonempty (Initial H f M U r) := by
  choose r place A port sub using w.select
  refine ⟨r,⟨⟨⟨A,?_⟩,place,port,sub⟩⟩⟩
  intro i j ne
  by_cases eq : owner j = owner i
  · apply Set.disjoint_left.mpr
    intro z u v
    have hj := endpt j
    have sj := sub j
    rw [eq] at hj sj
    apply (w.hot m s _ (mem i)).cross m.toMatching (mem i) (endpt i) hj
      (fun e => ne (Subtype.ext e))
    exact ((A i).via s (port i) (sub i) u).trans ((A j).via s (port j) sj v).symm
  exact (w.apart _ (mem i) _ (mem j) (Ne.symm eq)).mono (sub i) (sub j)


#print axioms Arm.outer
#print axioms Arm.via
#print axioms Initial
#print axioms Packing.initialize

end GNRS.Route
