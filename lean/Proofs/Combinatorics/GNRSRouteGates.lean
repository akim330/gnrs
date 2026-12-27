import Proofs.Combinatorics.GNRSRouteLayers

/-!
# Passing through a radial collar

The usable graph H consists of an inner region J, private radial
paths, and possibly unused ports. Each entrance g i has only one
neighbor in J. Outside J distinct entrances cannot communicate,
and only the specified rim port can reach a given entrance. There
is no valency condition on a vertex in J.

Propagate from a point in J outwards. After going out through an
entrance, a return must be to the same inside neighbor. Thus there
is a connection in the original reserve up to the designated
entrance using no other outside vertex.
-/

noncomputable section
open scoped Classical
namespace GNRS.Route
open SimpleGraph Disc Bend Set

variable {V : Type*} {n : ℕ} {G H : SimpleGraph V} {f : Fin n → V}
  {M : Family n} {U : Boxes V n} {p q : Chord n}
  {I L R A B C D F : Set V} {a b u v : Fin n} {x y z t : V}

variable {m : ℕ} {J : Set V} {g : Fin m → V}

/-- A possibly partial matching of outer ports to entrances in
the same cyclic order. -/
structure Gates (H : SimpleGraph V) (f : Fin n → V) (J : Set V) (g : Fin m → V) where
  distinct : Function.Injective g
  port : Fin m → Fin n
  one : Function.Injective port
  order : ∀ i j k, Between (port i) (port j) (port k) → Between i j k
  outside : ∀ i, f i ∉ J
  border : ∀ i, g i ∉ J
  next : Fin m → V
  cut : ∀ ⦃x y⦄, x ∉ J → y ∈ J → H.Adj x y → ∃ i, x = g i ∧ y = next i
  apart : ∀ i j, Via H Jᶜ (g i) (g j) → i = j
  outer : ∀ i j, Via H Jᶜ (g i) (f j) → port i = j

namespace Gates

variable (D : Gates H f J g)

/-- Maintain a return point in J while visiting an exterior vertex. -/
def trace (B : Set V) (x z : V) : Prop :=
  Via H (B ∩ J) x z ∨ ∃ i, Via H (B \ J) (g i) z ∧
    Via H (B ∩ J) x (D.next i) ∧ H.Adj (g i) (D.next i)

lemma step (hz : z ∈ B) (e : H.Adj y z) (h : D.trace B x y) : D.trace B x z := by
  rcases h with u|⟨i,p,q,k⟩
  · by_cases a : z ∈ J
    · exact .inl (u.step ⟨hz,a⟩ e)
    obtain ⟨i,rfl,t⟩ := D.cut a u.finish.2 e.symm
    subst y
    exact .inr ⟨i,Via.refl H ⟨hz,a⟩,u,e.symm⟩
  by_cases a : z ∈ J
  · obtain ⟨j,rfl,rfl⟩ := D.cut p.finish.2 a e
    have eq : i = j := D.apart i j (p.mono fun _ h => h.2)
    subst j
    exact .inl q
  exact .inr ⟨i,p.step ⟨hz,a⟩ e,q,k⟩

lemma reach (hx : x ∈ J) (p : Via H B (f a) x) :
    ∃ i, D.port i = a ∧ Via H (insert (g i) (B ∩ J)) (g i) x ∧ g i ∈ B := by
  obtain ⟨C,s,c,u,v⟩ := p
  have h : D.trace B x (f a) :=
    propagate (P := D.trace B x) c v (.inl (Via.refl H ⟨s v,hx⟩))
      (fun _ _ _ h e t => D.step (s h) e t) u
  rcases h with w|⟨i,p,q,k⟩
  · exact (D.outside a w.finish.2).elim
  exact ⟨i,D.outer i a (p.mono fun _ h => h.2),
    ((q.mono (Set.subset_insert _ _)).step (.inl rfl) k.symm).symm,p.start.1⟩

/-- Give a total inverse, but only use it on port positions
known to have a path into the protected region. -/
def index [NeZero m] := Function.invFun D.port

lemma index_port [NeZero m] (i) : D.index (D.port i) = i :=
  Function.leftInverse_invFun D.one i

lemma cross [NeZero m] (hx : x ∈ J) (p : Via H B (f a) x) :
    D.port (D.index a) = a ∧ Via H (insert (g (D.index a)) (B ∩ J)) (g (D.index a)) x ∧
      g (D.index a) ∈ B := by
  obtain ⟨i,rfl,c,h⟩ := D.reach hx p
  rw [D.index_port]
  exact ⟨rfl,c,h⟩


#print axioms Gates
#print axioms trace
#print axioms step
#print axioms reach
#print axioms index
#print axioms index_port
#print axioms cross

end Gates
end GNRS.Route
