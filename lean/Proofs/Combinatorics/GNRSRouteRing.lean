import Proofs.Combinatorics.GNRSRouteTwo
import Proofs.Combinatorics.GNRSBend

/-!
# Single-arm moves in an annulus

The exterior of I is a disk with one hole. We use precisely the
two separation tests on that annulus. A connected set joining two
ports and avoiding I blocks alternating paths, and blocks access
to I from one of the two open arcs. The smaller graph H consists
of the edges available to the rerouting operation.
-/

noncomputable section
open scoped Classical
namespace GNRS.Route
open SimpleGraph Disc Bend Set

variable {V ι : Type*} {n : ℕ} {G H : SimpleGraph V} {I Y S : Set V}
  {f : Fin n → V} {r : ι → V} {x y : V}

/-- A path from a specified port to some point of the inner region
that avoids a given barrier. -/
def Access (G : SimpleGraph V) (I C : Set V) (x : V) : Prop :=
  ∃ y ∈ I, Via G Cᶜ x y

/-- All connectivity tests are in the original graph. H is only
used for replacing the movable ends of a path. -/
structure Band (G H : SimpleGraph V) (I : Set V) (f : Fin n → V) : Prop where
  inj : Function.Injective f
  away : ∀ i, f i ∉ I
  sub : H ≤ G
  outer : ∀ ⦃x y⦄, H.Adj x y → x ∉ I
  block : ∀ ⦃a b c d⦄, Between a b c → Between c d a →
    ∀ C, (G.induce C).Connected → Disjoint C I → f a ∈ C → f c ∈ C →
      ¬Via G Cᶜ (f b) (f d) ∧ ¬(Access G I C (f b) ∧ Access G I C (f d))

/-- Every fixed end connects to I along protected vertices, avoiding
the fixed end of whichever other arm is moving. -/
def Tails (G : SimpleGraph V) (I Y : Set V) (r : ι → V) : Prop :=
  ∀ i j, i ≠ j → ∃ z ∈ I, Via G (Y \ {r i}) (r j) z

lemma Band.off (b : Band G H I f) {A : Set V} (c : (H.induce A).Connected)
    {a : Fin n} (h : f a ∈ A) : Disjoint A I :=
  Set.disjoint_left.mpr fun _ hy =>
    propagate c h (b.away a) (fun _ _ _ _ e _ => b.outer e.symm) hy

namespace Rack

variable {P Q : Rack H (Set.range f) Y r}

def foot (P : Rack H (Set.range f) Y r) (i : ι) : Fin n :=
  (P.arm i).source.choose

lemma foot_eq (P : Rack H (Set.range f) Y r) (i : ι) :
    f (P.foot i) = (P.arm i).tip :=
  (P.arm i).source.choose_spec

lemma foot_mem (P : Rack H (Set.range f) Y r) (i : ι) :
    f (P.foot i) ∈ nodes (P.arm i).path := by
  rw [P.foot_eq i]
  exact (P.arm i).line.finish

lemma foot_inj (P : Rack H (Set.range f) Y r) : Function.Injective P.foot := by
  intro i j eq
  by_contra ne
  exact Set.disjoint_left.mp (P.apart i j ne) (P.foot_mem i) (eq.symm ▸ P.foot_mem j)

lemma access (b : Band G H I f) (t : Tails G I Y r)
    {i j : ι} (ne : i ≠ j) (e : Q.arm j = P.arm j) :
    Access G I (nodes (P.arm i).path ∪ nodes (Q.arm i).path) (f (P.foot j)) := by
  obtain ⟨z,hz,u⟩ := t i j ne
  have c : (G.induce (nodes (P.arm j).path)).Connected :=
    (P.arm j).line.conn.mono fun _ _ a => b.sub a
  refine ⟨z,hz,(Via.along c ?_ (P.foot_mem j) (P.arm j).line.start).trans (u.mono ?_)⟩
  · rintro x hx (h|h)
    · exact Set.disjoint_left.mp (P.apart i j ne) h hx
    exact Set.disjoint_left.mp (Q.apart i j ne) h (by rwa [e])
  rintro x ⟨hy,off⟩ (h|h)
  · exact off ((P.arm i).clean x h hy)
  exact off ((Q.arm i).clean x h hy)

/-- Joining the old and new arms through their fixed end forms
a barrier. Ports strictly on opposite sides cannot both carry
unchanged arms with protected continuations. -/
lemma no_jump (b : Band G H I f) (t : Tails G I Y r)
    (i : ι) (same : ∀ j, j ≠ i → Q.arm j = P.arm j) (j k : ι)
    (h : Between (P.foot i) (P.foot j) (Q.foot i))
    (u : Between (Q.foot i) (P.foot k) (P.foot i)) : False := by
  have ij : i ≠ j := fun e => h.distinct.1 (congrArg P.foot e)
  have ik : i ≠ k := fun e => u.distinct.2.1 (congrArg P.foot e.symm)
  let C := nodes (P.arm i).path ∪ nodes (Q.arm i).path
  have c : (H.induce C).Connected :=
    induce_union_connected (P.arm i).line.conn.preconnected (Q.arm i).line.conn.preconnected
      ⟨r i,(P.arm i).line.start,(Q.arm i).line.start⟩
  have a : f (P.foot i) ∈ C := .inl (P.foot_mem i)
  have d : f (Q.foot i) ∈ C := .inr (Q.foot_mem i)
  exact (b.block h u C (c.mono fun _ _ e => b.sub e) (b.off c a) a d).2
    ⟨access b t ij (same _ ij.symm),access b t ik (same _ ik.symm)⟩


#print axioms GNRS.Route.Access
#print axioms Band
#print axioms Tails
#print axioms Band.off
#print axioms foot
#print axioms foot_eq
#print axioms foot_mem
#print axioms foot_inj
#print axioms access
#print axioms no_jump

end Rack
end GNRS.Route
