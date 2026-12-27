import Proofs.Combinatorics.GNRSFlagEdges

/-!
# Selecting one flag witness per unoriented edge

In a planar complement, one old boundary component represents
each contracted vertex. Choose one edge for each pair required by
a simple graph on distinct such vertices. The chosen edges are
unused, are pairwise different and have the prescribed labels.
-/

noncomputable section
open scoped Classical
namespace GNRS.Vortex.FlagMap
open SimpleGraph

variable {W I U : Type*} {G : SimpleGraph W} {H : SimpleGraph U}
  (D : FlagMap G I) {R : Set (Sym2 W)} {i j : I}

/-- Unordered vertex labels of a potential edge. -/
def ends (R : Set (Sym2 W)) (i : I) : Sym2 (D.boundary R) :=
  s(D.place R i, D.place R (D.a i))

lemma Plane.ends_same {D : FlagMap G I} (p : D.Plane R) (e : D.edge i = D.edge j) :
    D.ends R i = D.ends R j := by
  unfold ends
  rcases D.same_edge e with rfl | rfl | rfl | rfl
  · rfl
  · rw [D.ab,p.vertex,p.vertex]
  · rw [D.aa,Sym2.eq_swap]
  · rw [D.ab,p.vertex,p.vertex,D.aa,Sym2.eq_swap]

/-- Distinct vertex labels and a witnessing flag for each
adjacency suffice, with no assumption on other ambient edges. -/
structure Drawn (R : Set (Sym2 W)) (H : SimpleGraph U) where
  plane : D.Plane R
  x : U → D.boundary R
  inj : Function.Injective x
  edge : ∀ u v, H.Adj u v → ∃ i, D.place R i = x u ∧ D.place R (D.a i) = x v

namespace Drawn
variable {D} (A : D.Drawn R H)

/-- Choose once on each unoriented edge so that the same edge is
used for a pair and its reversal. -/
lemma available (e : H.edgeSet) : ∃ i, D.ends R i = Sym2.map A.x e.val := by
  obtain ⟨e,h⟩ := e
  induction e using Sym2.inductionOn with
  | _ u v =>
    obtain ⟨i,l,r⟩ := A.edge u v h
    exact ⟨i,by simp only [ends,l,r,Sym2.map_mk]⟩

def pick (e : H.edgeSet) : I := Classical.choose (A.available e)

lemma picked (e : H.edgeSet) : D.ends R (A.pick e) = Sym2.map A.x e.val :=
  Classical.choose_spec (A.available e)

/-- Original, uncontracted edge witnessing an adjacency. -/
def witness (e : H.edgeSet) : Sym2 W := D.edge (A.pick e)

lemma distinct : Function.Injective A.witness := by
  intro e f eq
  have h := A.plane.ends_same (i := A.pick e) (j := A.pick f) eq
  rw [A.picked,A.picked] at h
  exact Subtype.ext (Sym2.map.injective A.inj h)

/-- The witnesses will be added to R. -/
def more := R ∪ Set.range A.witness

lemma labels {i : I} {e : H.edgeSet} (he : D.edge i = A.witness e) :
    D.ends R i = Sym2.map A.x e.val :=
  (A.plane.ends_same (j := A.pick e) he).trans (A.picked e)

/-- An arbitrary flag on a chosen edge sees adjacent labels in
one of the two possible orders. -/
lemma oriented {i : I} {e : H.edgeSet} (he : D.edge i = A.witness e) :
    ∃ u v, H.Adj u v ∧ D.place R i = A.x u ∧ D.place R (D.a i) = A.x v := by
  have eq := A.labels he
  obtain ⟨e,h⟩ := e
  clear he
  induction e using Sym2.inductionOn with
  | _ u v =>
    change H.Adj u v at h
    rcases Sym2.eq_iff.mp eq with h₁ | h₂
    · exact ⟨u,v,h,h₁⟩
    · exact ⟨v,u,h.symm,h₂⟩

lemma fresh (e : H.edgeSet) : A.witness e ∉ R := by
  obtain ⟨u,v,h,l,r⟩ := A.oriented (i := A.pick e) (e := e) rfl
  intro old
  have eq := D.place_a (i := A.pick e) old
  exact h.ne (A.inj (l.symm.trans (eq.symm.trans r)))

lemma new_eq : A.more \ R = Set.range A.witness := by
  ext e
  constructor
  · rintro ⟨h,out⟩
    exact Or.resolve_left h out
  · rintro ⟨f,rfl⟩
    exact ⟨.inr ⟨f,rfl⟩,A.fresh f⟩

lemma count : (A.more \ R).ncard = H.edgeSet.ncard := by
  rw [A.new_eq,Set.ncard_range_of_injective A.distinct,Nat.card_coe_set_eq]

lemma see {i} (he : D.edge i ∈ A.more \ R) :
    ∃ u v, H.Adj u v ∧ D.place R i = A.x u ∧ D.place R (D.a i) = A.x v := by
  rw [A.new_eq] at he
  obtain ⟨e,h⟩ := he
  exact A.oriented h.symm

lemma realize {u v : U} (e : H.Adj u v) :
    ∃ i, D.edge i ∈ A.more \ R ∧ D.place R i = A.x u ∧ D.place R (D.a i) = A.x v := by
  let a : H.edgeSet := ⟨s(u,v),e⟩
  have mem : D.edge (A.pick a) ∈ A.more \ R := by rw [A.new_eq]; exact ⟨a,rfl⟩
  have h : D.ends R (A.pick a) = s(A.x u,A.x v) := A.picked a
  rcases Sym2.eq_iff.mp h with hl | ⟨h₁,h₂⟩
  · exact ⟨A.pick a,mem,hl⟩
  · exact ⟨D.a (A.pick a),by rwa [D.edge_a],h₂,by rwa [D.aa]⟩

/-- The selected witnesses give a simple test graph. -/
theorem web [Nonempty U]
    (degree : ∀ u, ∃ v w, H.Adj u v ∧ H.Adj u w ∧ v ≠ w) :
    D.Web R A.more (Set.range A.x) where
  start := A.plane
  sub := Set.subset_union_left
  inside := Set.union_subset A.plane.inside (by
    rintro _ ⟨e,rfl⟩
    exact D.edge_mem _)
  used := Set.range_nonempty _
  ends := by
    intro i e out
    obtain ⟨u,_,_,h,_⟩ := A.see (i := i) ⟨e,out⟩
    exact ⟨u,h.symm⟩
  loopless := by
    intro i e eq
    obtain ⟨u,v,h,l,r⟩ := A.see e
    exact h.ne (A.inj (l.symm.trans (eq.symm.trans r)))
  simple := by
    intro i j e g l r
    rw [A.new_eq] at e g
    obtain ⟨a,ea⟩ := e
    obtain ⟨b,eb⟩ := g
    have eq : D.ends R i = D.ends R j := by rw [ends,l,r,ends]
    rw [A.labels ea.symm,A.labels eb.symm] at eq
    have same : a = b := Subtype.ext (Sym2.map.injective A.inj eq)
    exact ea.symm.trans ((congrArg A.witness same).trans eb)
  another := by
    rintro _ ⟨u,rfl⟩ y
    obtain ⟨v,z,e,g,ne⟩ := degree u
    by_cases k : A.x v = y
    · obtain ⟨i,h,l,r⟩ := A.realize g
      exact ⟨i,h,l,fun he => ne (A.inj (k.trans (he.symm.trans r)))⟩
    · obtain ⟨i,h,l,r⟩ := A.realize e
      exact ⟨i,h,l,fun he => k (r.symm.trans he)⟩

variable [Finite W] [Finite I] [Nonempty U]
include A

/-- Edge bound phrased on the original graph, even if its ambient
representatives use very few of the available vertices. -/
theorem edges (gc : G.Connected) (degree : ∀ u, ∃ v w, H.Adj u v ∧ H.Adj u w ∧ v ≠ w) :
    H.edgeSet.ncard + 6 ≤ 3 * Nat.card U := by
  have h := (A.web degree).edges gc
  rwa [A.count,Set.ncard_range_of_injective A.inj] at h

/-- Transfer a two-coloring through the inverse of the injection
on the support. Its values elsewhere do not affect the count. -/
theorem bipartite_edges (gc : G.Connected)
    (degree : ∀ u, ∃ v w, H.Adj u v ∧ H.Adj u w ∧ v ≠ w)
    (color : U → Bool) (diff : ∀ x y, H.Adj x y → color x ≠ color y) :
    H.edgeSet.ncard + 4 ≤ 2 * Nat.card U := by
  let c := color ∘ Function.invFun A.x
  have good (i : I) (he : D.edge i ∈ A.more \ R) :
      c (D.place R i) ≠ c (D.place R (D.a i)) := by
    obtain ⟨u,v,h,l,r⟩ := A.see he
    rw [l,r]
    simp only [c,Function.comp_apply,Function.leftInverse_invFun A.inj _]
    exact diff _ _ h
  have h := (A.web degree).bipartite_edges gc c good
  rwa [A.count,Set.ncard_range_of_injective A.inj] at h

end Drawn

#print axioms Plane.ends_same
#print axioms Drawn
#print axioms Drawn.available
#print axioms Drawn.picked
#print axioms Drawn.distinct
#print axioms Drawn.labels
#print axioms Drawn.oriented
#print axioms Drawn.fresh
#print axioms Drawn.new_eq
#print axioms Drawn.count
#print axioms Drawn.see
#print axioms Drawn.realize
#print axioms Drawn.web
#print axioms Drawn.edges
#print axioms Drawn.bipartite_edges

end GNRS.Vortex.FlagMap
