import Proofs.Combinatorics.GNRSFlagObstruction
import Proofs.Combinatorics.GNRSRadialLaw

/-!
# Ordinary minors in a planar complement

Allow arbitrarily many isolated vertices, as arise when retaining
all surviving vortex vertices in the base. On vertices with an
incident edge, require distinct locations and one flag pair for
every adjacency. Give each old location its set of branch labels,
then contract like-labeled edges. Connectedness forces one new
location for each branch, and its label distinguishes it from all
other branches. This proves the two minor exclusions required by
the planar height theorem.
-/

noncomputable section
open scoped Classical
namespace GNRS.Vortex.FlagMap
open SimpleGraph Problem

variable {W I V U : Type*} {G : SimpleGraph W} {Q : SimpleGraph V} {H : SimpleGraph U}
  (D : FlagMap G I) {R : Set (Sym2 W)}

/-- A representation only on the support. An isolated vertex may
share its name with any other vertex. -/
structure Located (R : Set (Sym2 W)) (Q : SimpleGraph V) where
  plane : D.Plane R
  name : V → D.boundary R
  inj : Set.InjOn name Q.support
  edge : ∀ x y, Q.Adj x y → ∃ i, D.place R i = name x ∧ D.place R (D.a i) = name y

namespace Located
variable {D} (A : D.Located R Q)

/-- Every vertex of a branch with a neighboring branch lies in
the support. If needed, start towards a touching vertex. -/
lemma active {B : Set V} (hc : (Q.induce B).Connected) {x y : V}
    (hx : x ∈ B) (e : Q.Adj x y) (v : V) (hv : v ∈ B) : v ∈ Q.support := by
  by_cases eq : v = x
  · subst v
    exact e.mem_support_left
  have hr := (hc.preconnected ⟨v,hv⟩ ⟨x,hx⟩).map (Embedding.induce B).toHom
  exact Q.mem_support.mpr (hr.nonempty_neighborSet_left eq)

/-- After identifying the two ends of every internal edge the whole
connected branch maps to one point. -/
lemma constant {B : Set V} {L : Type*} (hc : (Q.induce B).Connected)
    (f : V → L) (step : ∀ x ∈ B, ∀ y ∈ B, Q.Adj x y → f x = f y)
    {x y : V} (hx : x ∈ B) (hy : y ∈ B) : f x = f y := by
  have walks {x y : B} (p : (Q.induce B).Walk x y) : f x = f y := by
    induction p with
    | nil => rfl
    | @cons x z y e _ ih => exact (step x x.property z z.property e).trans ih
  obtain ⟨p⟩ := hc.preconnected ⟨x,hx⟩ ⟨y,hy⟩
  exact walks p

variable [Finite W] [Finite I]
include A

/-- Draw any minor without isolated vertices by identifying its
connected branch sets. No simplicity of the contracted ambient map
is needed. -/
theorem minor (h : Minor H Q) (deg : ∀ u, ∃ v, H.Adj u v) :
    ∃ S, Nonempty (D.Drawn S H) := by
  obtain ⟨B,hc,hd,ht⟩ := h
  have used (u : U) (x : V) (hx : x ∈ B u) : x ∈ Q.support := by
    obtain ⟨v,e⟩ := deg u
    obtain ⟨y,hy,z,_,eyz⟩ := ht _ _ e
    exact active (hc u) hy eyz x hx
  let f : D.boundary R → Set U := fun z => {u | ∃ x ∈ B u, A.name x = z}
  have label (u : U) (x : V) (hx : x ∈ B u) : f (A.name x) = {u} := by
    ext v
    constructor
    · rintro ⟨y,hy,e⟩
      have same := A.inj (used v y hy) (used u x hx) e
      exact show v = u from by
        by_contra ne
        exact Set.disjoint_left.mp (hd v u ne) hy (same.symm ▸ hx)
    · rintro (rfl : v = u)
      exact ⟨x,hx,rfl⟩
  obtain ⟨S,_,q,r,coarse,last⟩ := A.plane.collapse (A.plane.respects.map f)
  choose rep hrep using D.place_onto R
  let g : V → D.boundary S := fun x => D.place S (rep (A.name x))
  have rename (i : I) (x : V) (e : D.place R i = A.name x) :
      D.place S i = g x := coarse i _ (e.trans (hrep _).symm)
  have single (u : U) (x y : V) (hx : x ∈ B u) (hy : y ∈ B u) : g x = g y := by
    apply constant (hc u) g _ hx hy
    intro a ha b hb e
    obtain ⟨i,ei,ej⟩ := A.edge a b e
    rw [← rename i a ei,← rename (D.a i) b ej]
    exact (last i (by simp only [Function.comp_apply,ei,ej,label u a ha,label u b hb])).symm
  choose t ht' using fun u => (show (B u).Nonempty from Set.nonempty_coe_sort.mp (hc u).nonempty)
  refine ⟨S,⟨⟨q,fun u => g (t u),?_,?_⟩⟩⟩
  · intro u v he
    have e := r.same (i := rep (A.name (t u))) (j := rep (A.name (t v))) he
    simp only [Function.comp_apply,hrep,label u _ (ht' u),label v _ (ht' v)] at e
    exact Set.singleton_injective e
  · intro u v e
    obtain ⟨x,hx,y,hy,adj⟩ := ht u v e
    obtain ⟨i,ei,ej⟩ := A.edge x y adj
    exact ⟨i,(rename i x ei).trans (single u x _ hx (ht' u)),
      (rename (D.a i) y ej).trans (single v y _ hy (ht' v))⟩

/-- The exact two exclusions used in the planar height input. -/
theorem excluded (gc : G.Connected) : Trace.TwoExcluded Q := by
  constructor
  · intro h
    obtain ⟨S,⟨a⟩⟩ := A.minor h (fun i => by
      obtain ⟨v,_,e,_⟩ := five_neighbors i
      exact ⟨v,e⟩)
    exact D.no_five S gc a
  · intro h
    obtain ⟨S,⟨a⟩⟩ := A.minor h (fun i => by
      obtain ⟨v,_,e,_⟩ := bipartite_neighbors i
      exact ⟨v,e⟩)
    exact D.no_bipartite S gc a

end Located

#print axioms Located.active
#print axioms Located.constant
#print axioms Located.minor
#print axioms Located.excluded

end GNRS.Vortex.FlagMap
