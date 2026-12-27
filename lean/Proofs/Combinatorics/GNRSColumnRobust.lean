import Proofs.Combinatorics.GNRSRadialLaw

/-!
# Deleting vertices in a fixed ambient graph

Use induced graphs on subsets throughout, including the empty set. A
cut has two nonempty sides and no edge joining them. A side witnessing
failure of preconnectedness can be chosen to avoid a prescribed vertex.
This formulation will let us compare cuts before and after contractions.
-/

noncomputable section
namespace GNRS.Column
open SimpleGraph Set

variable {V : Type*} {G : SimpleGraph V} {S T A : Set V} {k : ℕ} {x y : V}

/-- Connectivity after deleting any set of fewer than k vertices.
The size condition for k-connectivity will be stated separately. -/
def Robust (G : SimpleGraph V) (S : Set V) (k : ℕ) : Prop :=
  ∀ T : Set V, T.ncard < k → (G.induce (S \ T)).Preconnected

/-- Two disjoint connections between opposite pairs among four terminals. -/
def LinkedPair (G : SimpleGraph V) (S : Set V) (a b c d : V) : Prop :=
  ∃ A B : Set V, A ⊆ S ∧ B ⊆ S ∧ (G.induce A).Connected ∧ (G.induce B).Connected ∧
    Disjoint A B ∧ a ∈ A ∧ b ∈ B ∧ c ∈ A ∧ d ∈ B

/-- A nontrivial side of a cut of the graph restricted to S. -/
structure CutSide (G : SimpleGraph V) (S A : Set V) : Prop where
  sub : A ⊆ S
  inside : A.Nonempty
  outside : (S \ A).Nonempty
  closed : ∀ ⦃x y⦄, x ∈ A → y ∈ S → G.Adj x y → y ∈ A

/-- An edge must leave every proper nonempty subset of a connected
region. Follow a path to any vertex on the other side. -/
lemma edge_exits (h : (G.induce S).Preconnected) (sub : A ⊆ S)
    (hin : A.Nonempty) (hout : (S \ A).Nonempty) :
    ∃ x ∈ A, ∃ y ∈ S \ A, G.Adj x y := by
  obtain ⟨x, hx⟩ := hin
  obtain ⟨y, hy, ny⟩ := hout
  by_contra! bad
  have carry (v : S) (path : (G.induce S).Reachable ⟨x, sub hx⟩ v) : v.val ∈ A := by
    rw [reachable_iff_reflTransGen] at path
    induction path with
    | refl => exact hx
    | @tail u v _ e ih => exact by_contra fun hv => bad u.val ih v.val ⟨v.property, hv⟩ e
  exact ny (carry ⟨y, hy⟩ (h _ _))

lemma CutSide.disconnected (h : CutSide G S A) : ¬ (G.induce S).Preconnected := by
  intro hc
  obtain ⟨_, ha, _, ⟨hy, ny⟩, e⟩ := edge_exits hc h.sub h.inside h.outside
  exact ny (h.closed ha hy e)

/-- Choose as the cut side all vertices unreachable from the anchor. -/
lemma cut_avoiding (bad : ¬ (G.induce S).Preconnected) (hx : x ∈ S) :
    ∃ A, CutSide G S A ∧ x ∉ A := by
  let X : S := ⟨x,hx⟩
  let A := {y | ∃ hy : y ∈ S, ¬ (G.induce S).Reachable X ⟨y,hy⟩}
  have nx : x ∉ A := fun ⟨_, h⟩ => h .rfl
  refine ⟨A, ⟨fun _ ⟨h,_⟩ => h, ?_, ⟨x,hx,nx⟩, ?_⟩, nx⟩
  · by_contra empty
    have all (v : S) : (G.induce S).Reachable X v :=
      by_contra fun h => empty ⟨v.val,v.property,h⟩
    exact bad fun u v => (all u).symm.trans (all v)
  · rintro y z ⟨hy, h⟩ hz e
    exact ⟨hz, fun p => h (p.trans (Adj.reachable
      (show (G.induce S).Adj ⟨z,hz⟩ ⟨y,hy⟩ from e.symm)))⟩

/-- Every deleted vertex which is essential to the separation touches
the chosen side. Restore it and apply the cut criterion. -/
lemma CutSide.touches (cut : CutSide G (S \ insert x T) A)
    (conn : (G.induce (S \ T)).Preconnected) :
    ∃ v ∈ A, G.Adj x v := by
  obtain ⟨w, hw, nw⟩ := cut.outside
  have sub : (S \ insert x T) ⊆ S \ T := sdiff_subset_sdiff_right (subset_insert _ _)
  obtain ⟨v,hv,y,⟨hy,ny⟩,e⟩ :=
    edge_exits conn (cut.sub.trans sub) cut.inside ⟨w,sub hw,nw⟩
  have eq : y = x := by
    by_contra ne
    exact ny (cut.closed hv ⟨hy.1, fun h => (mem_insert_iff.mp h).elim ne hy.2⟩ e)
  exact ⟨v,hv,eq ▸ e.symm⟩

lemma Robust.preconnected (h : Robust G S k) (hk : 0 < k) :
    (G.induce S).Preconnected := by
  have eq : S \ ∅ = S := by ext; simp
  exact congrArg (fun U => (G.induce U).Preconnected) eq ▸ h ∅ (by simpa using hk)

#print axioms edge_exits
#print axioms CutSide.disconnected
#print axioms cut_avoiding
#print axioms CutSide.touches
#print axioms Robust.preconnected
end GNRS.Column
