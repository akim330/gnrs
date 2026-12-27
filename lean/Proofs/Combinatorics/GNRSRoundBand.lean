import Proofs.Combinatorics.GNRSRoundJordan
import Proofs.Combinatorics.GNRSRouteRing

/-!
# A usable annulus on the side of a circuit

Allow an arbitrary graph beyond a connected frontier R. Edges
before the frontier run on the designated side of the circuit.
If two alternating terminals both reach the exterior while
avoiding a barrier, stop at the frontier and connect there. This
would violate the side's no-cross condition.
-/

noncomputable section
open scoped Classical
namespace GNRS.Round
open SimpleGraph Disc Column Spin Set

variable {V : Type*} {G H : SimpleGraph V}
  {x y z a b c d : V} {L M P Q : List V} {A B S T : Set V}

open Bend
variable {I R C : Set V} {n : ℕ} {f : Fin n → V} {P : SimpleGraph V}

/-- P supplies the planar connections, including a connected
frontier. G need not contain the edges joining the frontier. -/
structure Frontier (G P : SimpleGraph V) (I R : Set V) : Prop where
  sub : R ⊆ I
  conn : (P.induce R).Connected
  before : ∀ ⦃x y⦄, x ∉ I → G.Adj x y → P.Adj x y ∧ (y ∈ I → y ∈ R)

namespace Frontier

variable (u : Frontier G P I R)
include u

lemma inside (c : (G.induce C).Connected) (d : Disjoint C I) : (P.induce C).Connected :=
  c.mono fun i _ e => (u.before (Set.disjoint_left.mp d i.property) e).1

lemma stop (hx : x ∉ I) (a : Route.Access G I C x) : Route.Access P R C x := by
  obtain ⟨y,h,⟨A,s,c,m,v⟩⟩ := a
  by_contra bad
  have reach : ∀ z ∈ A, z ∉ I ∧ Via P Cᶜ x z := by
    intro z hz
    apply Disc.propagate (P := fun t => t ∉ I ∧ Via P Cᶜ x t)
      c m ⟨hx,.refl P (s m)⟩ _ hz
    intro a _ b hb e k
    obtain ⟨edge,into⟩ := u.before k.1 e
    have step := k.2.step (s hb) edge
    exact ⟨fun i => bad ⟨b,into i,step⟩,step⟩
  exact (reach y v).1 h

lemma through (d : Disjoint C I) (hx : x ∉ I) (hy : y ∉ I)
    (a : Route.Access G I C x) (b : Route.Access G I C y) : Via P Cᶜ x y := by
  obtain ⟨i,hi,p⟩ := u.stop hx a
  obtain ⟨j,hj,q⟩ := u.stop hy b
  have mid : Via P Cᶜ i j :=
    Via.along u.conn (fun _ h c => Set.disjoint_left.mp d c (u.sub h)) hi hj
  exact (p.trans mid).trans q.symm

lemma transfer (d : Disjoint C I) (hx : x ∉ I) (hy : y ∉ I) (path : Via G Cᶜ x y) :
    Via P Cᶜ x y := by
  obtain ⟨A,s,c,m,v⟩ := path
  by_cases off : Disjoint A I
  · exact ⟨A,s,u.inside c off,m,v⟩
  obtain ⟨z,a,b⟩ := Set.not_disjoint_iff.mp off
  exact u.through d hx hy ⟨z,b,A,s,c,m,a⟩ ⟨z,b,A,s,c,v,a⟩

omit u in
lemma alternate (h : Flat.NoCross P Set.univ f) {i j k l}
    (a : Between i j k) (b : Between k l i)
    (c : (P.induce C).Connected) (m : f i ∈ C) (v : f k ∈ C) :
    ¬ Via P Cᶜ (f j) (f l) := by
  rintro ⟨B,t,e,bj,bl⟩
  have dis : Disjoint C B := Set.disjoint_left.mpr fun _ x y => t y x
  have r : i < j ∧ j < k ∧ k < l ∨ j < k ∧ k < l ∧ l < i ∨
      k < l ∧ l < i ∧ i < j ∨ l < i ∧ i < j ∧ j < k := by
    unfold Between at a b
    omega
  rcases r with ⟨u,w,x⟩|⟨u,w,x⟩|⟨u,w,x⟩|⟨u,w,x⟩
  · exact h _ _ _ _ u w x C B (subset_univ _) (subset_univ _) c e dis m v bj bl
  · exact h _ _ _ _ u w x B C (subset_univ _) (subset_univ _) e c dis.symm bj bl v m
  · exact h _ _ _ _ u w x C B (subset_univ _) (subset_univ _) c e dis v m bl bj
  · exact h _ _ _ _ u w x B C (subset_univ _) (subset_univ _) e c dis.symm bl bj m v

theorem band (inj : Function.Injective f) (off : ∀ i, f i ∉ I)
    (sub : H ≤ G) (away : ∀ ⦃x y⦄, H.Adj x y → x ∉ I)
    (plane : Flat.NoCross P Set.univ f) : Route.Band G H I f := by
  refine ⟨inj,off,sub,away,?_⟩
  intro i j k l a b C c dis m v
  have bad := alternate plane a b (u.inside c dis) m v
  exact ⟨fun p => bad (u.transfer dis (off _) (off _) p),
    fun q => bad (u.through dis (off _) (off _) q.1 q.2)⟩


#print axioms inside
#print axioms stop
#print axioms through
#print axioms transfer
#print axioms alternate
#print axioms band

end Frontier
#print axioms Frontier
end GNRS.Round
